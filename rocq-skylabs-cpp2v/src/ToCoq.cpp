/*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "AsmAnalysis.hpp"
#include "Assert.hpp"
#include "ClangPrinter.hpp"
#include "CommentScanner.hpp"
#include "CoqPrinter.hpp"
#include "Filter.hpp"
#include "FromClang.hpp"
#include "ModuleBuilder.hpp"
#include "PrePrint.hpp"
#include "SpecCollector.hpp"
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Type.h"
#include "clang/Basic/AddressSpaces.h"
#include "clang/Basic/FileManager.h"
#include "clang/Basic/TargetInfo.h"
#include "clang/Basic/Version.inc"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendAction.h"
#include "clang/Serialization/ASTReader.h"
#include <Formatter.hpp>
#include <algorithm>
#include <cerrno>
#include <cstdio>
#include <list>
#include <system_error>
#include <tuple>
#include <vector>

// Declares clang::SyntaxOnlyAction.
#include "SpecCollector.hpp"
#include "ToCoq.hpp"
#include "VlaChecks.hpp"
#include "clang/Frontend/FrontendActions.h"

using namespace clang;
using namespace fmt;

template <typename CLOSURE>
void with_open_file(const std::optional<std::string> path,
                    CLOSURE f /* void f(Formatter&) */) {
    if (path.has_value()) {
        const auto &target = *path;
        auto write_path = target == "-" ? target : target + ".partial";
        std::error_code ec;
        llvm::raw_fd_ostream output(write_path, ec);
        if (ec.value()) {
            logging::fatal() << write_path << ": " << ec.message() << "\n";
            logging::die();
        } else {
            Formatter fmt{output};
            f(fmt);
            fmt.flush();
            output.close();
            if (output.has_error()) {
                logging::fatal()
                    << write_path << ": " << output.error().message() << "\n";
                logging::die();
            }
            if (target != "-") {
                if (std::rename(write_path.c_str(), target.c_str()) != 0) {
                    std::error_code ec(errno, std::generic_category());
                    logging::fatal() << write_path << ": could not rename to "
                                     << target << ": " << ec.message() << "\n";
                    logging::die();
                }
            }
        }
    }
}

bool printDecl(const clang::Decl *decl, CoqPrinter &print,
               ClangPrinter &cprint) {
    return cprint.withDecl(decl).printDecl(print, decl);
}

namespace name_test {
static void bug(ClangPrinter &cprint, loc::loc loc, const std::string what) {
    cprint.error_prefix(logging::fatal(), loc) << "BUG: " << what << "\n";
    cprint.debug_dump(loc);
    logging::die();
}

static void test(const clang::Decl *decl, CoqPrinter &print,
                 ClangPrinter &cprint) {
    if (decl && decl->isImplicit() && isa<TypedefDecl>(decl))
        // Suppress clang's implicit typedefs
        return;
    else if (decl) {
        print.output() << fmt::line;
        std::string cmt;
        llvm::raw_string_ostream os{cmt};
        os << loc::trace(loc::of(decl), cprint.getContext());
        print.cmt(cmt) << fmt::nbsp;
        cprint.printName(print, *decl);
        print.output() << " ::" << fmt::line;
    } else
        bug(cprint, loc::none, "null declaration");
}
} // namespace name_test

void ToCoqConsumer::HandleTranslationUnit(clang::ASTContext &Context) {
    if (Context.getDiagnostics().getClient()->getNumErrors() == 0) {
        defineDeferredDefaults();
        // In C++20, there is always a reader, also if it has read no file.
        if (auto reader = compiler_->getASTReader();
            reader && reader->getModuleManager().size() != 0) {
            // The context does not have all types of these files, which the
            // checks below need.
            logging::fatal() << "error: cpp2v does not support precompiled "
                                "headers and modules\n";
            logging::die();
        }
        checkVlaBounds(Context);
        if (!assume_movable_asm_)
            asm_analysis::refuseNonVolatileBlocks(
                Context, compiler_->getHeaderSearchOpts().ResourceDir);
        toCoqModule(&Context, Context.getTranslationUnitDecl());
    }
}

// Sort the aliases by their names, in decreasing order.  Aliases with the same
// names keep the order of insertion, so that the output does not depend on the
// addresses of the declarations.
static std::vector<::Module::AliasEntry>
sortAliasList(const ::Module::AliasSet &al) {
    auto into_string = [](const clang::NamedDecl *d) -> std::string {
        if (not d)
            return "";
        return d->getQualifiedNameAsString();
    };

    using Entry = std::tuple<std::string, std::string, ::Module::AliasEntry>;
    std::vector<Entry> sorted;
    for (auto i : al)
        sorted.emplace_back(into_string(i.first), into_string(i.second), i);
    std::stable_sort(sorted.begin(), sorted.end(),
                     [](const Entry &a, const Entry &b) {
                         return std::tie(std::get<0>(b), std::get<1>(b)) <
                                std::tie(std::get<0>(a), std::get<1>(a));
                     });
    std::vector<::Module::AliasEntry> result;
    for (auto &i : sorted)
        result.push_back(std::get<2>(i));
    return result;
}

static const char *toCoqIntRank(clang::TargetInfo::IntType ty) {
    switch (ty) {
    case clang::TargetInfo::SignedChar:
    case clang::TargetInfo::UnsignedChar:
        return "int_rank.Ichar";
    case clang::TargetInfo::SignedShort:
    case clang::TargetInfo::UnsignedShort:
        return "int_rank.Ishort";
    case clang::TargetInfo::SignedInt:
    case clang::TargetInfo::UnsignedInt:
        return "int_rank.Iint";
    case clang::TargetInfo::SignedLong:
    case clang::TargetInfo::UnsignedLong:
        return "int_rank.Ilong";
    case clang::TargetInfo::SignedLongLong:
    case clang::TargetInfo::UnsignedLongLong:
        return "int_rank.Ilonglong";
    case clang::TargetInfo::NoInt:
        logging::fatal() << "TargetInfo has no integer type for uintptr_t, "
                            "size_t or ptrdiff_t\n";
        logging::die();
    }
    logging::fatal() << "Unknown TargetInfo integer type\n";
    logging::die();
}

// The size of `long`, as [abi.long_bits].
static const char *toCoqLongBits(const clang::ASTContext &ctxt) {
    switch (ctxt.getTypeSize(ctxt.LongTy)) {
    case 32:
        return "abi.Long32";
    case 64:
        return "abi.Long64";
    }
    logging::fatal() << "cpp2v does not support this target: long has "
                     << ctxt.getTypeSize(ctxt.LongTy) << " bits\n";
    logging::die();
}

static const char *toCoqSigned(bool isSigned) {
    return isSigned ? "Signed" : "Unsigned";
}

static const char *toCoqEndian(const clang::TargetInfo &target) {
    if (target.isBigEndian())
        return "Big";
    always_assert(target.isLittleEndian());
    return "Little";
}

static const char *toCoqLangVersion(const clang::LangOptions &lang) {
    if (lang.CPlusPlus26)
        return "lang_version.Cpp26";
    if (lang.CPlusPlus23)
        return "lang_version.Cpp23";
    if (lang.CPlusPlus20)
        return "lang_version.Cpp20";
    if (lang.CPlusPlus17)
        return "lang_version.Cpp17";
    if (lang.CPlusPlus14)
        return "lang_version.Cpp14";
    if (lang.CPlusPlus11)
        return "lang_version.Cpp11";
    if (lang.CPlusPlus)
        return "lang_version.Cpp03";

    logging::fatal() << "cpp2v requires a C++ language mode\n";
    logging::die();
}

// BRiCk takes the size of [long] from the ABI (32 or 64 bits). It fixes the
// size of the other integer ranks (e.g. [Tint] is 32 bits) and the sizes of
// [wchar_t] (32 bits), [char16_t] and [char32_t] (see [char_type.bytesN]).
// Through [UNSAFE_align_is_size_int] and [align_is_size_ptr], it equates
// the alignment of integers and pointers with their size. Record
// layouts and alignments that cpp2v takes from Clang are only consistent with
// BRiCk on targets that agree. Examples are x86_64, aarch64 and arm32 Linux.
// BRiCk also assumes the sizes of pointers to members of the Itanium C++ ABI.
// Two kinds of target are not supported: i386, where [long long] has
// alignment 4 (SkyLabsAI/BRiCk#598), and 64-bit Windows, where [wchar_t] has
// 16 bits (SkyLabsAI/BRiCk#599).
//
// BRiCk assumes that a copy keeps the bits of a NaN ([float_result]). On i386,
// x87 loads change a signalling NaN to a quiet one, also with -malign-double,
// which gives [long long] alignment 8.
static void checkTargetLayout(const clang::ASTContext &ctxt) {
    const struct {
        clang::QualType ty;
        uint64_t bits;
        const char *name;
    } ints[] = {{ctxt.ShortTy, 16, "short"},
                {ctxt.IntTy, 32, "int"},
                {ctxt.LongLongTy, 64, "long long"}};
    for (const auto &i : ints) {
        if (ctxt.getTypeSize(i.ty) != i.bits ||
            ctxt.getTypeAlign(i.ty) != i.bits) {
            logging::fatal()
                << "cpp2v does not support this target: BRiCk "
                   "assumes that "
                << i.name << " has size and alignment " << i.bits << " bits\n";
            logging::die();
        }
    }
    const auto long_bits = ctxt.getTypeSize(ctxt.LongTy);
    if ((long_bits != 32 && long_bits != 64) ||
        ctxt.getTypeAlign(ctxt.LongTy) != long_bits) {
        logging::fatal() << "cpp2v does not support this target: BRiCk "
                            "assumes that long has size and alignment 32 "
                            "bits or 64 bits\n";
        logging::die();
    }
    const struct {
        clang::QualType ty;
        uint64_t bits;
        const char *name;
    } chars[] = {{ctxt.WCharTy, 32, "wchar_t"},
                 {ctxt.Char16Ty, 16, "char16_t"},
                 {ctxt.Char32Ty, 32, "char32_t"}};
    for (const auto &c : chars) {
        if (ctxt.getTypeSize(c.ty) != c.bits) {
            logging::fatal()
                << "cpp2v does not support this target: BRiCk "
                   "assumes that "
                << c.name << " has size " << c.bits << " bits\n";
            logging::die();
        }
    }
    const auto ptr = ctxt.VoidPtrTy;
    if (ctxt.getTypeAlign(ptr) != ctxt.getTypeSize(ptr)) {
        logging::fatal() << "cpp2v does not support this target: BRiCk "
                            "assumes that pointers are aligned to their size\n";
        logging::die();
    }
    // [abi.member_pointer_bitsize] computes the sizes of pointers to members
    // as the Itanium C++ ABI does. In the Microsoft ABI, the size depends on
    // the inheritance of the class. With [-fc++-abi], Clang uses the given ABI
    // for these sizes, and the ABI of the target elsewhere, so check both.
    if (!ctxt.getTargetInfo().getCXXABI().isItaniumFamily() ||
        !clang::TargetCXXABI(ctxt.getCXXABIKind()).isItaniumFamily()) {
        logging::fatal() << "cpp2v does not support this target: BRiCk "
                            "assumes the Itanium C++ ABI\n";
        logging::die();
    }
    if (ctxt.getTargetInfo().getTriple().getArch() == llvm::Triple::x86) {
        logging::fatal() << "cpp2v does not support this target: BRiCk "
                            "assumes that a copy keeps the bits of a "
                            "signalling NaN\n";
        logging::die();
    }
}

static fmt::Formatter &printAbi(fmt::Formatter &out,
                                const clang::ASTContext &ctxt) {
    checkTargetLayout(ctxt);
    const auto &target = ctxt.getTargetInfo();
    return out << "(abi.mkT " << toCoqLongBits(ctxt) << fmt::nbsp
               << toCoqIntRank(target.getUIntPtrType()) << fmt::nbsp
               << toCoqIntRank(target.getSizeType()) << fmt::nbsp
               << toCoqIntRank(target.getPtrDiffType(clang::LangAS::Default))
               << fmt::nbsp << toCoqSigned(ctxt.getLangOpts().CharIsSigned)
               << fmt::nbsp
               << toCoqSigned(
                      clang::TargetInfo::isTypeSigned(target.getWCharType()))
               << fmt::nbsp << toCoqEndian(target) << fmt::nbsp
               << toCoqLangVersion(ctxt.getLangOpts()) << fmt::nbsp
               << fmt::BOOL(ctxt.getLangOpts().SizedDeallocation) << fmt::nbsp
               << fmt::BOOL(ctxt.getLangOpts().AlignedAllocation) << fmt::nbsp
               << target.getNewAlign() / target.getCharWidth() << fmt::nbsp
               << fmt::BOOL(ctxt.getLangOpts().CXXExceptions) << fmt::nbsp
               << fmt::BOOL(ctxt.getLangOpts().Exceptions &&
                            !ctxt.getLangOpts().IgnoreExceptions)
               << fmt::nbsp
               << target.getExnObjectAlignment() / target.getCharWidth()
               << ")";
}

void printCache(::Module &mod, Cache &cache, CoqPrinter &print,
                ClangPrinter &cprint, bool noimport = false) {

    auto preprint = [&](const Decl *decl) {
        auto cp = cprint.withDecl(decl);
        PRINTER<clang::Type> type_fn = [&](auto prefix, auto num, auto *type) {
            print.output() << "#[local] Definition " << prefix << num
                           << " : type := ";
            cp.printType(print, type, loc::of(type));
            print.output() << "." << fmt::line;
        };
        PRINTER<clang::NamedDecl> name_fn = [&](auto prefix, auto num,
                                                auto *decl) {
            print.output() << "#[local] Definition " << prefix << num
                           << " : name := ";
            cp.printName(print, decl, loc::of(decl));
            print.output() << "." << fmt::line;
        };
        prePrintDecl(decl, cache, type_fn, name_fn);
    };

    if (not noimport) {
        print.output() << "Import skylabs.lang.cpp.parser." << fmt::line
                       << fmt::line;
    }

    for (auto decl : mod.declarations()) {
        preprint(decl);
    }
    for (auto decl : mod.definitions()) {
        preprint(decl);
    }
    print.output() << fmt::line;
}

void ToCoqConsumer::writeTemplates(const char *name, Cache &cache,
                                   fmt::Formatter &fmt, clang::ASTContext &ctxt,
                                   ::Module &mod, bool noimport) {
    CoqPrinter print(fmt, /*templates*/ true, cache);
    ClangPrinter cprint(compiler_, &ctxt, trace_, comment_, typedefs_);

    if (not noimport) {
        print.output() << "Import skylabs.lang.cpp.mparser." << fmt::line
                       << "#[local] Open Scope pstring_scope." << fmt::line
                       << fmt::line;
    }

    print.output() << "Definition " << name
                   << " : Mtranslation_unit :=" << fmt::indent << fmt::line
                   << "Eval reduce_translation_unit in Mtranslation_unit.decls"
                   << fmt::nbsp;

    print.begin_list();
    for (auto decl : mod.template_declarations()) {
        // if (sharing)
        //     prePrintDecl(decl, c, print, cprint);
        if (printDecl(decl, print, cprint))
            print.cons();
    }
    for (auto decl : mod.template_definitions()) {
        if (printDecl(decl, print, cprint))
            print.cons();
    }
    print.end_list();

    print.output() << "." << fmt::outdent << fmt::line;
}

/**
 * Assumes that the plugin is already `Require`d.
 */
void ToCoqConsumer::writeStatic(const char *name, Cache &cache,
                                fmt::Formatter &fmt, clang::ASTContext &ctxt,
                                ::Module &mod, bool noimport) {
    CoqPrinter print(fmt, /*templates*/ false, cache);
    ClangPrinter cprint(compiler_, &ctxt, trace_, comment_, typedefs_);

    if (not noimport) {
        print.output() << "Import skylabs.lang.cpp.parser." << fmt::line
                       << "#[local] Open Scope pstring_scope." << fmt::line
                       << fmt::line;
    }

    if (attributes_.has_value()) {
        print.output() << "#[" << attributes_.value() << "]" << fmt::line;
    }
    print.output() << "cpp.prog " << name << fmt::indent << fmt::line;
    print.output() << "abi ";
    printAbi(print.output(), ctxt) << fmt::line;
    print.output() << "defns" << fmt::indent;

    for (auto decl : mod.declarations()) {
        printDecl(decl, print, cprint);
    }
    for (auto decl : mod.definitions()) {
        printDecl(decl, print, cprint);
    }
    for (auto &[from, to] : sortAliasList(mod.aliases())) {
        if (from) {
            guard::ctor _{print, "Dusing_namespace"};
            cprint.printName(print, *from) << fmt::nbsp;
            cprint.printName(print, *to);
        } else {
            guard::ctor _{print, "Dglobal_using_namespace"};
            cprint.printName(print, *to);
        }
    }
    for (auto decl : mod.asserts()) {
        printDecl(decl, print, cprint);
    }

    // TODO I still need to generate the initializer

    print.output() << "." << fmt::outdent << fmt::outdent << fmt::line;
}

void ToCoqConsumer::toCoqModule(clang::ASTContext *ctxt,
                                clang::TranslationUnitDecl *decl) {

#if 0
    NoInclude noInclude(ctxt->getSourceManager());
    FromComment fromComment(ctxt);
    std::list<Filter*> filters;
    filters.push_back(&noInclude);
    filters.push_back(&fromComment);
    Combine<Filter::What::NOTHING, Filter::max> filter(filters);
#endif
    SpecCollector specs;
    Default filter(Filter::What::DEFINITION);

    ::Module mod(trace_);

    bool templates = templates_file_.has_value() ||
                     (output_file_.has_value() && output_templates_) ||
                     name_test_file_.has_value();
    FindVirtualDestructorDeallocation(decl, compiler_->getSema());
    BuildHandlerVariableInits(decl, compiler_->getSema());
    build_module(decl, mod, filter, specs, compiler_, elaborate_, templates,
                 pruning_);

    auto parser = [&](CoqPrinter &print) -> auto & {
        StringRef coqmod(print.templates() ? "skylabs.lang.cpp.mparser"
                                           : "skylabs.lang.cpp.parser");
        return print.output()
               << (interactive_.has_value() ? "Import " : "Require Import ")
               << coqmod << "." << fmt::line << fmt::line;
    };

    auto bytestring = [&](CoqPrinter &print) -> auto & {
        return print.output()
               << "#[local] Open Scope pstring_scope." << fmt::line;
    };

    auto check_types = [&](Formatter &fmt, const char* name) {
      if (!interactive_.has_value()) {
        fmt << fmt::line << "Require skylabs.lang.cpp.syntax.typed.";
      }
      fmt << fmt::line
          << "Goal typed.decltype.check_tu "
          << interactive_.value_or("source")
          << " = trace.Success tt. Proof. vm_compute; reflexivity. Abort."
          << fmt::line;
    };

    auto static_and_templates = [&](Formatter &fmt) {
        /* This block generates the following setup:

        ```
        (* top-level Require & Import *)
        (* pre-printing (when sharing is enabled) *)
        cpp.prog static__source abi ... defns ... (* non-template declarations *)
        Definition meta__source : Mtranslation_unit := ... (* templates *)
        Definition source :=
          skylabs.lang.cpp.mparser.tu.with_templates static__source meta__source.
        (* with --check-types: a type-checking [Goal] *)
        ```
        */
        Cache cache;

        if (interactive_.has_value()) {
            fmt << "Require skylabs.lang.cpp.parser." << fmt::line
                << "Require skylabs.lang.cpp.mparser." << fmt::line
                << "Section __cpp_prog." << fmt::line << fmt::indent
                << "Import skylabs.lang.cpp.parser." << fmt::line;

        } else {
            fmt << "Require Import skylabs.lang.cpp.parser.plugin.cpp2v."
                << fmt::line << "Require Import skylabs.lang.cpp.parser."
                << fmt::line << "Require skylabs.lang.cpp.mparser." << fmt::line
                << fmt::line;
        }
        fmt << "#[local] Open Scope pstring_scope." << fmt::line;

        if (this->sharing_) {
            CoqPrinter static_print(fmt, /*templates*/ false, cache);
            ClangPrinter static_cprint(compiler_, ctxt, trace_, comment_,
                                       typedefs_);
            printCache(mod, cache, static_print, static_cprint, true);
        }

        // BEGIN: Section static
        // fmt << "Section static." << fmt::indent << fmt::line;

        std::string static_name{"static__"};
        static_name += interactive_.value_or("source");

        writeStatic(static_name.c_str(), cache, fmt, *ctxt, mod, true);

        // fmt << fmt::outdent << "End static." << fmt::line << fmt::line;
        // END: Section static

        // BEGIN: Section meta
        // fmt << "Section meta." << fmt::indent << fmt::line;

        std::string meta_name{"meta__"};
        meta_name += interactive_.value_or("source");

        writeTemplates(meta_name.c_str(), cache, fmt, *ctxt, mod);

        // fmt << fmt::outdent << "End meta." << fmt::line << fmt::line;
        // END: Section meta

        if (interactive_.has_value()) {
            fmt << fmt::outdent << "End __cpp_prog." << fmt::line;
        }

        fmt << "Definition " << interactive_.value_or("source")
            << " := skylabs.lang.cpp.mparser.tu.with_templates " << static_name
            << " " << meta_name << "." << fmt::line;

        if (check_types_) {
            check_types(fmt, interactive_.value_or("source").c_str());
        }
    };

    auto static_only =
        [&](Formatter &fmt) {
            Cache cache;
            CoqPrinter print(fmt, /*templates*/ false, cache);
            ClangPrinter cprint(compiler_, ctxt, trace_, comment_, typedefs_);

            if (interactive_.has_value()) {
                // Since we are in interactive mode, the parser is already
                // loaded; however, it is important that we limit our
                // side-effects
                print.output() << "Section cpp_prog__" << interactive_.value()
                               << "__." << fmt::line;
            } else {
                print.output()
                    << "Require Import skylabs.lang.cpp.parser.plugin.cpp2v."
                    << fmt::line;
            }
            // parser(print);
            // bytestring(print) << fmt::line;

            if (this->sharing_) {
                printCache(mod, cache, print, cprint);
            }

            writeStatic(interactive_.value_or("source").c_str(), cache, fmt,
                        *ctxt, mod);

            // Close the section if we opened one
            if (interactive_.has_value()) {
                print.output() << "End cpp_prog__" << interactive_.value()
                               << "__." << fmt::line;
            }

            if (check_types_) {
                check_types(fmt, interactive_.value_or("source").c_str());
            }
        };

    auto templates_only = [&](Formatter &fmt) {
        // This output has no ABI record, thus [printAbi] does not do the check.
        checkTargetLayout(*ctxt);
        Cache cache;
        fmt << "Require skylabs.lang.cpp.mparser." << fmt::line;

        writeTemplates("templates", cache, fmt, *ctxt, mod);
    };

    if (output_templates_) {
        with_open_file(output_file_, static_and_templates);
    } else {
        with_open_file(output_file_, static_only);
    }

    with_open_file(templates_file_, templates_only);

    with_open_file(name_test_file_, [&](Formatter &fmt) {
        Cache c;
        CoqPrinter print(fmt, /*templates*/ true, c);
        ClangPrinter cprint(compiler_, ctxt, trace_, comment_);

        auto testnames = [&](const std::string id,
                             std::function<void()> k) -> auto & {
            print.output() << fmt::line << "Definition " << id
                           << " : list Mname :=" << fmt::indent << fmt::line;
            print.begin_list();
            k();
            print.end_list();
            return print.output() << "." << fmt::outdent << fmt::line;
        };

        parser(print);
        bytestring(print);

        testnames("module_names", [&]() {
            for (auto decl : mod.declarations()) {
                name_test::test(decl, print, cprint);
            }
            for (auto decl : mod.definitions()) {
                name_test::test(decl, print, cprint);
            }
        });
        testnames("template_names", [&]() {
            for (auto decl : mod.template_declarations()) {
                name_test::test(decl, print, cprint);
            }
            for (auto decl : mod.template_definitions()) {
                name_test::test(decl, print, cprint);
            }
        });
    });
}
