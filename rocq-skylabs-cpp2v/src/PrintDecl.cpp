/*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "Assert.hpp"
#include "ClangPrinter.hpp"
#include "CoqPrinter.hpp"
#include "DeclVisitorWithArgs.h"
#include "Formatter.hpp"
#include "FromClang.hpp"
#include "Logging.hpp"
#include "OpaqueNames.hpp"
#include "Template.hpp"
#include "config.hpp"
#include "clang/AST/ASTContext.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "clang/AST/Decl.h"
#include "clang/AST/GlobalDecl.h"
#include "clang/AST/Mangle.h"
#include "clang/AST/RecordLayout.h"
#include "clang/Basic/Builtins.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Sema/Sema.h"
#include <clang/AST/DeclCXX.h>
#include <clang/AST/Type.h>
#include <clang/Basic/Version.inc>
#include <optional>
#include <utility>
#include <vector>

using namespace clang;

const char *templateArgumentKindName(TemplateArgument::ArgKind);

[[noreturn]] static void fatal(ClangPrinter &cprint, loc::loc loc,
                               StringRef msg) {
    cprint.error_prefix(logging::fatal(), loc) << "error: " << msg << "\n";
    cprint.debug_dump(loc);
    logging::die();
}

static raw_ostream &unsupported(ClangPrinter &cprint, loc::loc loc,
                                const Twine &msg) {
    auto &os = cprint.error_prefix(logging::unsupported(), loc)
               << "warning: unsupported " << msg << "\n";
    cprint.debug_dump(loc);
    return os;
}

static CallingConv getCallingConv(const Type *type, ClangPrinter &cprint,
                                  loc::loc loc) {
    if (auto ft = dyn_cast_or_null<FunctionType>(type)) {
        return ft->getCallConv();
    } else if (auto at = dyn_cast_or_null<AttributedType>(type)) {
        return getCallingConv(at->getModifiedType().getTypePtr(), cprint, loc);
    } else if (auto toe = dyn_cast_or_null<TypeOfExprType>(type)) {
        return getCallingConv(toe->desugar().getTypePtr(), cprint, loc);
    } else if (type) {
        auto desugared = type->getUnqualifiedDesugaredType();
        if (desugared != type)
            return getCallingConv(desugared, cprint, loc);
        fatal(cprint, loc,
              "getCallingConv: FunctionDecl type is not a FunctionType");
    } else
        fatal(cprint, loc,
              "getCallingConv: FunctionDecl type is not a FunctionType");
}

fmt::Formatter &ClangPrinter::printCallingConv(CoqPrinter &print,
                                               const FunctionDecl &decl) {
    if (ClangPrinter::debug && trace(Trace::Decl))
        trace("printCallingConv", loc::of(decl));
    auto loc = loc::of(decl);
    auto cc = getCallingConv(decl.getType().getTypePtr(), *this, loc);
    return printCallingConv(print, cc, loc);
}

// Template specializations
namespace {

/**
Decide if `decl` is an implicit C++ special member function.

These can show up in specialized structures but do not arise in
templated structures (where it is generally impossible to decide if a
given structure should have a given implicit).
*/
static bool isImplicitSpecialMethod(const Decl &decl) {
    if (!decl.isImplicit())
        return false;
    // Order matters: constructors and destructors are methods.
    if (auto d = dyn_cast<CXXConstructorDecl>(&decl))
        return d->isDefaultConstructor() || d->isCopyConstructor() ||
               d->isMoveConstructor();
    if (isa<CXXDestructorDecl>(&decl))
        return true;
    if (auto d = dyn_cast<CXXMethodDecl>(&decl))
        return d->isCopyAssignmentOperator() || d->isMoveAssignmentOperator();
    return false;
}

/// Decide if `decl` arose from template specialization
static bool isSpecialized(const Decl &decl) {
    if (isImplicitSpecialMethod(decl))
        return false;
    if (isa<EnumConstantDecl>(&decl))
        return false; // avoid too many warnings

    // We conservatively avoid recoverPattern. Instead, we check the
    // declaration and its context for specializations.

    if (recoverSpecialization(decl))
        return true;
    for (auto ctx = decl.getDeclContext(); ctx; ctx = ctx->getParent()) {
        if (recoverSpecialization(*cast<Decl>(ctx)))
            return true;
    }
    return false;
}

/// Decide if `decl` is a template, or lives in a template scope
static bool isTemplate(const Decl &decl) {
    if (recoverTemplate(decl))
        return true;
    for (auto ctx = decl.getDeclContext(); ctx; ctx = ctx->getParent()) {
        if (recoverTemplate(*cast<Decl>(ctx)))
            return true;
    }
    return false;
}
} // namespace

const NamedDecl *recoverPattern(const Decl &decl) {
    // Declarations synthesized by template specialization include
    // pointers back to the "patterns" they specialize.
    if (auto d = dyn_cast<CXXRecordDecl>(&decl)) {
        if (auto pat = d->getInstantiatedFromMemberClass())
            return pat;
        return d->getTemplateInstantiationPattern();
    } else if (auto d = dyn_cast<FunctionDecl>(&decl)) {
        if (auto pat = d->getInstantiatedFromMemberFunction())
            return pat;
        if (auto pat = d->getInstantiatedFromDecl())
            return pat;
        return d->getTemplateInstantiationPattern();
    } else if (auto d = dyn_cast<EnumDecl>(&decl)) {
        if (auto pat = d->getInstantiatedFromMemberEnum())
            return pat;
        return d->getTemplateInstantiationPattern();
    } else if (auto d = dyn_cast<VarDecl>(&decl)) {
        if (auto pat = d->getInstantiatedFromStaticDataMember())
            return pat;
        return d->getTemplateInstantiationPattern();
    } else
        return nullptr;
}

[[nodiscard]] static bool
printSpecialization(CoqPrinter &print, const Decl &decl, ClangPrinter &cprint) {
    if (!print.templates() || !isSpecialized(decl))
        return false;

    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printSpecialization", loc::of(decl));

    if (auto pat = recoverPattern(decl)) {
        guard::ctor _(print, "Dinstantiation");
        cprint.printNameComment(print, decl) << fmt::nbsp;
        cprint.printNameAsKey(print, decl) << fmt::nbsp;
        cprint.printNameComment(print, *pat) << fmt::nbsp;
        cprint.printNameAsKey(print, *pat) << fmt::nbsp;
        cprint.printTemplateArgsForDecl(print, decl);
        return true;
    } else {
        unsupported(cprint, loc::of(decl), "template specialization");
        return false;
    }
}

// BRiCk names a symbol by its C++ name, and the linker by its link name.
// [Dlink] records for each variable and function what the link-time checks
// ([link_check]) need:
// - the link name: the asm label, or else the mangled name (Itanium ABI; the
//   name itself for a name that is not mangled, such as <<extern "C">>);
// - whether the link name is the mangled name of the symbol;
// - whether the symbol has internal linkage (<<static>>, unnamed namespace);
// - whether it is weak (<<weak>>, <<weakref>>, <<weak_import>>);
// - an <<alias>>, <<weakref>> or <<ifunc>> target, which gives the storage
//   or code of another symbol.
// Clang puts <<alias>> and <<ifunc>> only on the definition, so look at
// every redeclaration.
template <typename D>
static void printLinkOf(CoqPrinter &print, const D &decl, GlobalDecl gd,
                        GVALinkage linkage, ClangPrinter &cprint) {
    std::string sym;
    llvm::raw_string_ostream os{sym};
    const AsmLabelAttr *label = nullptr;
    for (auto *r : decl.redecls())
        if (auto *a = r->template getAttr<AsmLabelAttr>())
            label = a;
    auto &mangle = cprint.getMangleContext();
    bool mangled = false;
    if (label) {
        // The prefix "\01" tells LLVM to use the rest of the label as is; it
        // is not part of the link name.
        StringRef s = label->getLabel();
        s.consume_front("\01");
        os << s;
    } else if (mangle.shouldMangleDeclName(&decl)) {
        mangle.mangleName(gd, os);
        mangled = true;
    } else
        os << decl.getName();
    // Function multiversioning (a Clang extension: <<target>>,
    // <<target_version>>, <<target_clones>>, <<cpu_specific>>,
    // <<cpu_dispatch>>) gives all versions one mangled name. CodeGen adds a
    // suffix for each version, and a resolver selects a version at run time.
    // Add the version attribute to the link name, so that two versions of a
    // function have two link names. [mangled] does not change: the suffix is
    // not part of the Itanium mangled name.
    if (auto fd = dyn_cast<FunctionDecl>(&decl); fd && fd->isMultiVersion())
        for (auto *a : fd->attrs())
            if (isa<TargetAttr, TargetVersionAttr, TargetClonesAttr,
                    CPUSpecificAttr, CPUDispatchAttr>(a)) {
                os << ".";
                a->printPretty(os, cprint.getContext().getPrintingPolicy());
            }

    guard::ctor _(print, "Dlink");
    cprint.printNameAsKey(print, decl) << fmt::nbsp;
    print.str(sym) << fmt::nbsp;
    print.boolean(mangled) << fmt::nbsp;
    print.boolean(linkage == GVA_Internal) << fmt::nbsp;
    print.boolean(llvm::any_of(decl.redecls(),
                               [](const D *r) { return r->isWeak(); }))
        << fmt::nbsp;
    auto target = [&](StringRef ctor, StringRef s) {
        guard::ctor _s(print, "Some", false);
        guard::ctor _t(print, ctor, false);
        print.str(s);
    };
    for (auto *r : decl.redecls()) {
        if (auto *a = r->template getAttr<AliasAttr>())
            return target("LTalias", a->getAliasee());
        if (auto *a = r->template getAttr<WeakRefAttr>();
            a && !a->getAliasee().empty())
            return target("LTalias", a->getAliasee());
        if (auto *a = r->template getAttr<IFuncAttr>())
            return target("LTifunc", a->getResolver());
    }
    print.none();
}

// BRiCk names a record or enum type by its structured name, which can lose
// parts of the C++ name. For example, the template arguments <<int**>> and
// <<int* __restrict*>> give the same structured name. [Dtype_link] records
// the Itanium mangled name of the type, which identifies it. If one
// structured name has two mangled names in a unit, the parser makes the type
// unsupported.
static void printTypeLink(CoqPrinter &print, const TagDecl &decl,
                          ClangPrinter &cprint) {
    auto &ctxt = cprint.getContext();
#if CLANG_VERSION_MAJOR >= 22
    QualType type = ctxt.getCanonicalTagType(&decl);
#else
    QualType type = ctxt.getCanonicalType(QualType(decl.getTypeForDecl(), 0));
#endif
    std::string key;
    llvm::raw_string_ostream os{key};
    cprint.getMangleContext().mangleCXXRTTIName(type, os);

    guard::ctor _(print, "Dtype_link");
    cprint.printNameAsKey(print, decl) << fmt::nbsp;
    print.str(key);
}

static void printLink(CoqPrinter &print, const Decl &decl,
                      ClangPrinter &cprint) {
    auto &ctxt = cprint.getContext();
    if (auto td = dyn_cast<TagDecl>(&decl)) {
        printTypeLink(print, *td, cprint);
    } else if (auto vd = dyn_cast<VarDecl>(&decl)) {
        if (vd->hasGlobalStorage())
            printLinkOf(print, *vd, GlobalDecl(vd),
                        ctxt.GetGVALinkageForVariable(vd), cprint);
    } else if (auto fd = dyn_cast<FunctionDecl>(&decl)) {
        GlobalDecl gd(fd);
        if (auto cd = dyn_cast<CXXConstructorDecl>(fd))
            gd = GlobalDecl(cd, Ctor_Complete);
        else if (auto dd = dyn_cast<CXXDestructorDecl>(fd))
            gd = GlobalDecl(dd, Dtor_Complete);
        printLinkOf(print, *fd, gd, ctxt.GetGVALinkageForFunction(fd),
                    cprint);
    }
}

/// Print an untemplated declaration
template <typename T>
using Printer = fmt::Formatter &(*)(CoqPrinter &, const T &, ClangPrinter &,
                                    const ASTContext &);

template <typename T> struct DeclPrinter {
    /* Return [nullptr] if valid, an error message otherwise. */
    using Valid = const char *(*)(const T &, const ASTContext &);
    static const char *alwaysValid(const T &, const ASTContext &) {
        return nullptr;
    }

    /* Print an invalid declaration as an opaque one, carrying the error
       message, and return [true]; or print nothing and return [false]. */
    using Opaque = bool (*)(CoqPrinter &, const T &, ClangPrinter &,
                            const ASTContext &, const char *);

    const StringRef ctor;
    const StringRef templated_ctor;
    const Valid invalid;
    const Printer<T> print_body;
    const Opaque print_opaque;

    DeclPrinter() = delete;
    DeclPrinter(StringRef c, StringRef tc, Printer<T> p, Valid v = alwaysValid,
                Opaque o = nullptr)
        : ctor{c}, templated_ctor{tc}, invalid(v), print_body{p},
          print_opaque{o} {
        always_assert(p != nullptr);
    }

    /// Project a decl D from an inhabitant of T
    template <typename D> using ToDecl = const D &(*)(const T &);

    template <typename D> static inline const D &toDeclDecl(const D &decl) {
        return decl;
    }

    /// Set context using ClangPrinter::withDeclContext and emit
    ///
    /// - `(ctor name body)` if `decl` is neither a template nor a
    /// specialization,
    ///
    /// - `(Dinstantiation ..)` if `decl` is a specialization.

    template <typename D = T, ToDecl<D> unbox = toDeclDecl>
    [[nodiscard]] bool print(const T &box, CoqPrinter &print,
                             ClangPrinter &cprint,
                             const ASTContext &ctxt) const {
        const D &decl = unbox(box);
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("DeclPrinter::print", loc::of(decl));
        auto printDecl = [&](ClangPrinter &cprint) {
            if (print.templates()) {
                // We print untemplated code and template specializations
                // elsewhere.
                if (!decl.isTemplated() || isSpecialized(decl))
                    return false;

                guard::ctor _(print, templated_ctor);
                cprint.printNameComment(print, decl) << fmt::nbsp;
                cprint.printTemplateParamsForDecl(print, decl) << fmt::nbsp;
                cprint.printNameAsKey(print, decl) << fmt::nbsp;
                print_body(print, box, cprint, ctxt);
                return true;
            } else {
                {
                    guard::ctor _(print, ctor);
                    cprint.printNameComment(print, decl) << fmt::nbsp;
                    cprint.printNameAsKey(print, decl) << fmt::nbsp;
                    print_body(print, box, cprint, ctxt);
                }
                printLink(print, decl, cprint);
                return true;
            }
        };
        auto printDeclWith = [&]() {
            auto cp = cprint.withDecl(&decl);
            if (auto msg = invalid(box, ctxt)) {
                if (!print.templates() && print_opaque &&
                    print_opaque(print, box, cp, ctxt, msg))
                    return true;
                {
                    guard::ctor _(print, print.templates()
                                             ? "Dtemplated_unsupported"
                                             : "Dunsupported");
                    cp.printName(print, decl) << fmt::nbsp;
                    print.str(msg);
                }
                // A definition that cpp2v does not support is still in the
                // linked program.
                if (!print.templates())
                    printLink(print, decl, cp);
                return true;
            } else {
                return printDecl(cp);
            }
        };
        return printDeclWith() || printSpecialization(print, decl, cprint);
    }
};

// Incomplete types
namespace {
static fmt::Formatter &printType(CoqPrinter &print, const TypeDecl &decl,
                                 ClangPrinter &cprint, const ASTContext &ctxt) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printType", loc::of(decl));
    return print.output();
}
} // namespace
static const DeclPrinter Dtype("Dtype", "Dtemplated_type", printType,
                               DeclPrinter<TypeDecl>::alwaysValid);

// Type aliases
namespace {
static fmt::Formatter &printTypedef(CoqPrinter &print,
                                    const TypedefNameDecl &decl,
                                    ClangPrinter &cprint,
                                    const ASTContext &ctxt) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printTypedef", loc::of(decl));
    // An aligned typedef prints as a use of it does (see [typedefAlign]).
    const auto type = ctxt.getTypeDeclType(&decl);
    if (const auto *td = dyn_cast<TypedefType>(type.getTypePtr()))
        if (typedefAlign(ctxt, td))
            return cprint.printQualType(print, type, loc::of(decl));
    return cprint.printQualType(print, decl.getUnderlyingType(), loc::of(decl));
}
} // namespace
static const DeclPrinter Dtypedef("Dtypedef", "Dtemplated_typedef",
                                  printTypedef,
                                  DeclPrinter<TypedefNameDecl>::alwaysValid);

// Structures and unions
namespace {

static fmt::Formatter &printClassName(CoqPrinter &print, const RecordDecl &decl,
                                      ClangPrinter &cprint) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printClassName", loc::of(decl));

    if (print.templates()) {
        /*
        NOTE: Locally, we know `decl` is a template, making it
        reasonable to synthesize _all_ template arguments from
        parameters. Nevertheless, we leave it to the type printer (and
        VisitInjectedClassNameType) to handle argument synthesis
        because such types get printed from other contexts.
        */
        guard::ctor _{print, "Ndependent'", false};
#if CLANG_VERSION_MAJOR >= 22
        QualType q = decl.getASTContext().getTagType(
            ElaboratedTypeKeyword::None, std::nullopt, &decl, false);
        return cprint.printType(print, *q.getTypePtr(), loc::of(decl));
#else
        return cprint.printType(print, decl.getTypeForDecl(), loc::of(decl));
#endif
    } else
        return cprint.printName(print, decl);
}

static fmt::Formatter &printClassName(CoqPrinter &print, const RecordDecl *decl,
                                      ClangPrinter &cprint, loc::loc loc) {
    if (decl)
        return printClassName(print, *decl, cprint);
    else
        fatal(cprint, loc, "null class name");
}

static fmt::Formatter &printClassName(CoqPrinter &print, const Type &type,
                                      ClangPrinter &cprint, loc::loc loc) {
    if (auto decl = type.getAsCXXRecordDecl()) {
        return printClassName(print, *decl, cprint);
    } else {
        guard::ctor _{print, "Nunsupported"};
        return print.output()
               << "\"printClassName: " << type.getTypeClassName() << "\"";
    }
}

static fmt::Formatter &printClassName(CoqPrinter &print, const Type *type,
                                      ClangPrinter &cprint, loc::loc loc) {
    if (type) {
        return printClassName(print, *type, cprint, loc);
    } else {
        fatal(cprint, loc, "null class name type");
    }
}
static fmt::Formatter &printClassName(CoqPrinter &print, QualType type,
                                      ClangPrinter &cprint, loc::loc loc) {
    return printClassName(print, type.getTypePtrOrNull(), cprint, loc);
}

/// Print a [LayoutInfo]. Its offset is measured in *bits* (see the comment on
/// [LayoutInfo] in [lang/cpp/syntax/decl.v]); callers must convert. Note that
/// clang reports field offsets in bits ([getFieldOffset]) but base-class
/// offsets in [CharUnits] ([getBaseClassOffset]).
static fmt::Formatter &printLayoutInfo(CoqPrinter &print, uint64_t bit_offset) {
    guard::ctor _(print, "Build_LayoutInfo");
    return print.output() << bit_offset;
}

static const RecordDecl *getTypeAsRecord(const ValueDecl &decl) {
    if (auto type = decl.getType().getTypePtrOrNull()) {
        if (auto tag = type->getAsTagDecl())
            return dyn_cast<RecordDecl>(tag);
        return nullptr;
    } else
        return nullptr;
}

static fmt::Formatter &printAnonymousFieldName(CoqPrinter &print,
                                               const FieldDecl &field,
                                               ClangPrinter &cprint) {
    if (auto rd = dyn_cast<CXXRecordDecl>(field.getParent())) {
        if (rd->isLambda()) {
            llvm::DenseMap<const ValueDecl *, FieldDecl *> captures;
            FieldDecl *this_capture;
            rd->getCaptureFields(captures, this_capture);
            if (this_capture == &field) {
                return print.output() << "field_name.CaptureThis";
            } else {
                for (auto &i : captures) {
                    if (i.second == &field) {
                        guard::ctor _(print, "field_name.CaptureVar");
                        return cprint.printCaptureVarName(print, *rd,
                                                          *i.first);
                    }
                }
            }
            // Clang also stores captured VLA bounds in anonymous fields.
            // They have no captured variable; retain a distinct field name.
            unsupported(cprint, loc::of(field),
                        "anonymous lambda capture field");
            guard::ctor _(print, "field_name.Anon", false);
            return print.output() << field.getFieldIndex();
        }
    }
    if (auto rec = getTypeAsRecord(field)) {
        return cprint.printName(print, rec, loc::of(field), false);
    } else {
        unsupported(cprint, loc::of(field),
                    "anonymous field not of record type");
        guard::ctor _(print, "field_name.Id", false);
        return print.str("<anonymous field not of record type>");
    }
}
} // namespace

fmt::Formatter &ClangPrinter::printCaptureVarName(CoqPrinter &print,
                                                  const CXXRecordDecl &lambda,
                                                  const ValueDecl &var) {
    // BRiCk identifies fields by name, so the fields of one closure need
    // distinct names. A capture pack ([vs...] or [...vs = e]) expands into one
    // field per element, each capturing a distinct variable spelled [vs]; name
    // them [vs], [vs...1], ... in field order. "..." cannot occur in an
    // identifier, so these names cannot clash with other captures.
    llvm::DenseMap<const ValueDecl *, FieldDecl *> captures;
    FieldDecl *this_capture;
    lambda.getCaptureFields(captures, this_capture);
    auto it = captures.find(&var);
    always_assert(it != captures.end() && "variable is not captured");
    const FieldDecl *target = it->second;
    llvm::DenseMap<const FieldDecl *, const ValueDecl *> field_vars;
    for (auto &i : captures)
        field_vars[i.second] = i.first;
    unsigned offset = 0;
    for (auto fd : lambda.fields()) {
        if (fd == target)
            break;
        auto other = field_vars.lookup(fd);
        if (other && other->getIdentifier() == var.getIdentifier())
            ++offset;
    }
    if (!offset)
        return print.str(var.getName());
    return print.str((var.getName() + "..." + Twine(offset)).str());
}

fmt::Formatter &ClangPrinter::printFieldName(CoqPrinter &print,
                                             const FieldDecl &field, loc::loc) {
    if (auto id = field.getIdentifier()) {
        guard::ctor _(print, "field_name.Id", false);
        return print.str(id->getName());
    }
    return printAnonymousFieldName(print, field, *this);
}

namespace {
static Expr *fieldInitializer(const FieldDecl &field, ClangPrinter &cprint) {
    if (auto expr = field.getInClassInitializer())
        return expr;

    // Clang can leave a specialization's default member initializer unparsed
    // until it is used. Recover literal integral copy-initializers without
    // instantiating arbitrary defaults: unused defaults may be ill-formed.
    if (field.getInClassInitStyle() != ICIS_CopyInit ||
        !field.getType()->isIntegralType(cprint.getContext()))
        return nullptr;
    auto parent = dyn_cast<CXXRecordDecl>(field.getParent());
    auto pattern = parent ? parent->getTemplateInstantiationPattern() : nullptr;
    if (!pattern || pattern == parent)
        return nullptr;
    auto index = field.getFieldIndex();
    for (auto patternField : pattern->fields()) {
        if (patternField->getFieldIndex() != index)
            continue;
        auto expr = patternField->getInClassInitializer();
        if (!expr || (!isa<IntegerLiteral>(expr->IgnoreParens()) &&
                      !isa<CXXBoolLiteralExpr>(expr->IgnoreParens())))
            return nullptr;
        auto converted = cprint.getCompiler().getSema().PerformImplicitConversion(
            expr, field.getType(),
#if CLANG_VERSION_MAJOR >= 20
            AssignmentAction::Initializing);
#else
            Sema::AA_Initializing);
#endif
        return converted.isInvalid() ? nullptr : converted.get();
    }
    return nullptr;
}

static fmt::Formatter &printFieldInitializer(CoqPrinter &print,
                                             const FieldDecl &field,
                                             ClangPrinter &cprint) {
    if (auto expr = fieldInitializer(field, cprint)) {
        guard::some _(print);
        OpaqueNames names;
        return cprint.printMemberInitAt(print, expr, field, names);
    } else
        return print.none();
}

// A field whose address the record layout aligns less than its type needs.
struct UnderAlignedField {
    // The largest power of two, in bits, dividing both the record's
    // alignment and the field's offset: the alignment the layout guarantees.
    uint64_t align;
    // The canonical field type with all constant array layers stripped.
    QualType elem;
};

// The field [index] of a record with layout [layout] is under-aligned when
// the alignment the layout guarantees for its address is smaller than the
// alignment BRiCk assumes for its innermost array element type (see
// [modelTypeAlign]) or prints for its type (see [printedTypeAlign]).
static std::optional<UnderAlignedField>
underAlignedField(const FieldDecl &field, unsigned index,
                  const ASTRecordLayout &layout, const ASTContext &ctxt) {
    const uint64_t recordAlign = ctxt.toBits(layout.getAlignment());
    const uint64_t offset = layout.getFieldOffset(index);
    const uint64_t align =
        offset == 0 ? recordAlign : std::min(recordAlign, offset & -offset);
    auto elem = field.getType().getCanonicalType();
    while (auto array = ctxt.getAsConstantArrayType(elem))
        elem = array->getElementType().getCanonicalType();
    // The alignment BRiCk assumes for an object of the printed type. An
    // aligned typedef in the field's type can state more than the layout
    // guarantees (e.g. under <<#pragma pack>>).
    const auto natural = std::max(modelTypeAlign(ctxt, elem),
                                  printedTypeAlign(ctxt, field.getType()));
    if (natural <= align)
        return std::nullopt;
    return UnderAlignedField{align, elem};
}

// Whether BRiCk can represent an under-aligned field of this element type,
// by wrapping it in [Trealigned].
static const char *unsupportedUnderAligned(const UnderAlignedField &f);

static const char *unsupportedUnderAligned(const UnderAlignedField &f) {
    if (f.elem->isReferenceType())
        return "under-aligned reference members are not supported";
    if (f.elem->isScalarType())
        return nullptr;
    if (f.elem->isRecordType())
        return "under-aligned fields of class type are not supported";
    return "under-aligned fields of this type are not supported";
}

static fmt::Formatter &printFields(const RecordDecl &decl,
                                   const ASTRecordLayout *layout,
                                   CoqPrinter &print, ClangPrinter &cprint) {
    auto i = 0;
    return print.list(decl.fields(), [&](auto field) {
        if (!field)
            fatal(cprint, loc::of(decl), "null field");
        if (field->isBitField())
            fatal(cprint, loc::of(field), "bit fields are not supported");

        guard::ctor _(print, "mkMember", i != 0);
        cprint.printFieldName(print, *field, loc::of(field)) << fmt::nbsp;
        auto &ctxt = cprint.getContext();
        auto under =
            layout ? underAlignedField(*field, i, *layout, ctxt) : std::nullopt;
        if (under) {
            if (auto msg = unsupportedUnderAligned(*under))
                fatal(cprint, loc::of(field), msg);
            auto align = ctxt.toCharUnitsFromBits(under->align).getQuantity();
            cprint.printRealignedQualType(print, field->getType(), align,
                                          loc::of(field));
        } else
            cprint.printQualType(print, field->getType(), loc::of(field));
        print.output() << fmt::nbsp;
        print.boolean(field->isMutable()) << fmt::nbsp;
        printFieldInitializer(print, *field, cprint) << fmt::nbsp;
        auto li = layout ? layout->getFieldOffset(i++) : 0;
        printLayoutInfo(print, li);
    });
    return print.output();
}

// Print the name of the class named by a base specifier.
static fmt::Formatter &printBaseName(const CXXRecordDecl &decl,
                                     const clang::Type *type,
                                     CoqPrinter &print, ClangPrinter &cprint) {
    if (auto record = type->getAsCXXRecordDecl())
        return cprint.printName(print, record, loc::of(type));
    guard::ctor _(print, "Ndependent'");
    return cprint.printType(print, type, loc::of(decl));
}

/// Print the direct base classes of `decl` with their offsets. With
/// `skip_virtual`, print only the non-virtual ones (see `printVStruct`).
static fmt::Formatter &printStructBases(const CXXRecordDecl &decl,
                                        const ASTRecordLayout *layout,
                                        CoqPrinter &print,
                                        ClangPrinter &cprint,
                                        bool skip_virtual = false) {
    return print.list_filter(decl.bases(), [&](CXXBaseSpecifier base) {
        auto fatal = [&](StringRef msg) NORETURN {
            auto loc = loc::refine(loc::of(decl), base.getTypeSourceInfo());
            ::fatal(cprint, loc, msg);
        };

        if (base.isVirtual()) {
            if (skip_virtual)
                return false;
            fatal("virtual base classes are not supported");
        }

        auto type = base.getType().getTypePtrOrNull();
        if (!type)
            fatal("null base class");

        guard::ctor _(print, "mkBase");
        printBaseName(decl, type, print, cprint) << fmt::nbsp;
        auto record = type->getAsCXXRecordDecl();
        auto li = layout && record ? cprint.getContext().toBits(
                                         layout->getBaseClassOffset(record))
                                   : 0;
        printLayoutInfo(print, li);
        return true;
    });
}

// The direct bases inherited `private` or `protected` ([s_nonpublic_bases]).
// With `skip_virtual`, only the non-virtual ones (see `printVStruct`).
static fmt::Formatter &printStructNonPublicBases(const CXXRecordDecl &decl,
                                                 CoqPrinter &print,
                                                 ClangPrinter &cprint,
                                                 bool skip_virtual = false) {
    return print.list_filter(decl.bases(), [&](CXXBaseSpecifier base) {
        if (base.getAccessSpecifier() == AS_public ||
            (skip_virtual && base.isVirtual()))
            return false;
        auto type = base.getType().getTypePtrOrNull();
        if (!type)
            fatal(cprint, loc::of(decl), "null base class");
        printBaseName(decl, type, print, cprint);
        return true;
    });
}

bool is_pure_virtual(const clang::FunctionDecl &d) {
#if 18 <= CLANG_VERSION_MAJOR
    return d.isPureVirtual();
#else
    return d.isPure();
#endif
}

static fmt::Formatter &printStructVirtuals(CoqPrinter &print,
                                           const CXXRecordDecl &decl,
                                           ClangPrinter &cprint) {
    return print.list_filter(decl.methods(), [&](auto m) {
        if (!m)
            fatal(cprint, loc::of(decl), "null method");
        if (not m->isVirtual())
            return false;
        guard::ctor _(print, is_pure_virtual(*m) ? "pure_virt" : "impl_virt",
                      false);
        cprint.printName(print, m, loc::of(decl));
        return true;
    });
}

static fmt::Formatter &printStructOverrides(CoqPrinter &print,
                                            const CXXRecordDecl &decl,
                                            ClangPrinter &cprint) {
    guard::list _(print);
    for (auto m : decl.methods()) {
        if (!m)
            fatal(cprint, loc::of(decl), "null method");
        // Pure virtual methods override too: [struct B : A { int f() override = 0; }]
        // must link [A::f()] to [B::f()] so that [dispatch] can continue
        // the chain into derived classes that override [B::f()].
        if (m->isVirtual()) {
            for (auto o : m->overridden_methods()) {
                print.output() << "(";
                cprint.printName(print, o, loc::of(m)) << fmt::tuple_sep;
                cprint.printName(print, *m) << ")" << fmt::cons;
            }
        }
    }
    return print.output();
}

static fmt::Formatter &printDeleteName(CoqPrinter &print,
                                       const CXXRecordDecl &decl,
                                       ClangPrinter &cprint) {
    auto dtor = decl.getDestructor();
    const FunctionDecl *del = nullptr;
    if (dtor) {
        auto found = VirtualDestructorDeallocation(*dtor);
        // A class that [FindVirtualDestructorDeallocation] did not visit would
        // get [None] here and [Some] in a translation unit that defines the
        // destructor. Stop instead.
        if (!found && NeedsDestructorDeallocationLookup(decl))
            fatal(cprint, loc::of(decl),
                  "no lookup of the deallocation function of a virtual "
                  "destructor");
        // Clang selects the function at the definition of the destructor. A
        // type-aware function that this translation unit sees can come after
        // that definition, in each translation unit, so cpp2v cannot know
        // which function the program calls.
        if (IsLateTypeAwareDeallocation(*dtor))
            fatal(cprint, loc::of(decl),
                  "unsupported: the deallocation function of this virtual "
                  "destructor is a type-aware operator delete, and the "
                  "destructor is not defined in this translation unit");
        del = found.value_or(nullptr);
    }
    if (del) {
        guard::some _(print);
        return cprint.printName(print, *del);
    } else
        return print.none();
}

static fmt::Formatter &printTriviallyDestructible(CoqPrinter &print,
                                                  const CXXRecordDecl &decl,
                                                  ClangPrinter &cprint) {
    return print.output() << fmt::BOOL(decl.hasTrivialDestructor());
}

/// Whether overload resolution can use the copy or move constructor [ctor]:
/// it is not deleted, and it is eligible ([special]/6: its constraints hold,
/// and no other constructor of the same kind is more constrained).
static bool eligibleCopyOrMove(const CXXConstructorDecl &ctor) {
    return ctor.isCopyOrMoveConstructor() && !ctor.isDeleted() &&
           !ctor.isIneligibleOrNotSelected();
}

/// Whether the implementation can make a temporary copy of an object of this
/// class when a function call passes or returns it by value, by
/// [class.temporary]/3: the class has at least one eligible copy or move
/// constructor, each such constructor is trivial, and the destructor is
/// trivial or deleted. Clang does this when it passes the class in registers
/// (`canPassInRegisters`); see `trivialForCallsOnly` for the classes that only
/// Clang's rule includes.
static bool standardPassByTemporary(const CXXRecordDecl &decl) {
    // This is Clang's `canPassInRegisters` for the Itanium C++ ABI, with
    // "trivial" in place of "trivial for calls". The implicit members are not
    // always declared yet, so ask for them too.
    bool has_eligible = false;
    if (decl.needsImplicitCopyConstructor() &&
        !decl.defaultedCopyConstructorIsDeleted()) {
        if (!decl.hasTrivialCopyConstructor())
            return false;
        has_eligible = true;
    }
    if (decl.needsImplicitMoveConstructor() &&
        !decl.defaultedMoveConstructorIsDeleted()) {
        if (!decl.hasTrivialMoveConstructor())
            return false;
        has_eligible = true;
    }
    for (auto ctor : decl.ctors())
        if (eligibleCopyOrMove(*ctor)) {
            if (!ctor->isTrivial())
                return false;
            has_eligible = true;
        }
    // If all copy and move constructors are deleted, the object is always
    // constructed in place (guaranteed copy elision).
    auto dtor = decl.getDestructor();
    return has_eligible &&
           (decl.hasTrivialDestructor() || (dtor && dtor->isDeleted()));
}

/// Whether GCC is sure to construct an object of this class in place because
/// of a copy or move that is not trivial: the class or a subobject has a
/// virtual function, a virtual base, or an eligible copy or move constructor
/// that the program declares and that is not trivial. An implicit constructor
/// does not count: GCC does not always look at it.
static bool gccNonTrivialCopy(const CXXRecordDecl &decl) {
    if (decl.isDynamicClass())
        return true;
    for (auto ctor : decl.ctors())
        if (eligibleCopyOrMove(*ctor) && !ctor->isImplicit() &&
            !ctor->isTrivial())
            return true;
    auto subobject = [](QualType type) {
        auto rec = type->getBaseElementTypeUnsafe()->getAsCXXRecordDecl();
        rec = rec ? rec->getDefinition() : nullptr;
        return rec && gccNonTrivialCopy(*rec);
    };
    for (auto &base : decl.bases())
        if (subobject(base.getType()))
            return true;
    for (auto field : decl.fields())
        if (subobject(field->getType()))
            return true;
    return false;
}

/// Whether GCC can make a temporary copy of this class
/// (SkyLabsAI/BRiCk#822). GCC copies more classes than [class.temporary]/3
/// allows, because it does not see that an implicit copy or move constructor is
/// deleted or not trivial, or that a constructor is not eligible. An example is
/// a class with a base or member that has a deleted copy constructor. This can
/// also be true for a class that GCC does not copy.
static bool gccPassByTemporary(const CXXRecordDecl &decl) {
    auto dtor = decl.getDestructor();
    if (gccNonTrivialCopy(decl) ||
        !(decl.hasTrivialDestructor() || (dtor && dtor->isDeleted())))
        return false;
    // GCC sees that the implicit copy constructor is deleted only if the class
    // declares a move constructor or a move assignment operator.
    if (!decl.hasUserDeclaredCopyConstructor() &&
        !decl.hasUserDeclaredMoveConstructor() &&
        !decl.hasUserDeclaredMoveAssignment())
        return true;
    for (auto ctor : decl.ctors())
        if (ctor->isCopyOrMoveConstructor() && !ctor->isImplicit() &&
            !ctor->isDeleted())
            return true;
    return false;
}

/// Whether an implementation that we support can make a temporary copy of an
/// object of this class when a function call passes or returns it by value.
static bool passByTemporary(const CXXRecordDecl &decl) {
    return decl.isDependentContext() || !decl.isCompleteDefinition() ||
           standardPassByTemporary(decl) || gccPassByTemporary(decl);
}

/// Whether Clang passes this class in registers although [class.temporary]/3
/// does not allow a temporary copy. `[[clang::trivial_abi]]` causes this, on
/// the class or on the class of a subobject: Clang then ignores the
/// constructors and the destructor that are not trivial, copies the bytes,
/// and destroys a by-value parameter in the callee.
static bool trivialForCallsOnly(const CXXRecordDecl &decl) {
    return decl.isCompleteDefinition() && !decl.isDependentContext() &&
           decl.canPassInRegisters() && !standardPassByTemporary(decl);
}

/// Whether the class or a subobject has a virtual function, a virtual base, or
/// a copy or move constructor that is not trivial. This includes the
/// constructors that are deleted or not eligible, because GCC can look at them.
static bool anyNonTrivialCopy(const CXXRecordDecl &decl) {
    if (decl.isDynamicClass())
        return true;
    for (auto ctor : decl.ctors())
        if (ctor->isCopyOrMoveConstructor() && !ctor->isTrivial())
            return true;
    auto subobject = [](QualType type) {
        auto rec = type->getBaseElementTypeUnsafe()->getAsCXXRecordDecl();
        rec = rec ? rec->getDefinition() : nullptr;
        return rec && anyNonTrivialCopy(*rec);
    };
    return llvm::any_of(decl.bases(),
                        [&](auto &b) { return subobject(b.getType()); }) ||
           llvm::any_of(decl.fields(),
                        [&](auto f) { return subobject(f->getType()); });
}

/// Whether GCC 14 and 15 compile this function to wrong code
/// (SkyLabsAI/BRiCk#861): it is the call operator of a lambda with captures, its
/// explicit object parameter is not a reference, and GCC can pass this
/// parameter by invisible reference. GCC then reads the captures from the
/// pointer to the object, as if this pointer were the object. This function can
/// also be true for a correct lambda, for example if the body does not use a
/// capture.
///
/// `s_pass_by_temporary` in the AST does not decide this: it is set if the
/// standard permits a temporary copy, also if GCC does not make one. An example
/// is a closure with two captures, where one makes the copy constructor not
/// trivial, and the other one deletes it. `anyNonTrivialCopy` includes these
/// classes.
static bool gccMisreadsCaptures(const CXXMethodDecl &decl) {
    if (!decl.getParent()->isLambda() ||
        !decl.isExplicitObjectMemberFunction() ||
        decl.getParent()->captures().empty() || decl.isDependentContext())
        return false;
    auto type = decl.getParamDecl(0)->getType();
    if (type->isReferenceType())
        return false;
    // The class of the object can be derived from the closure type.
    auto rec = type->getAsCXXRecordDecl();
    rec = rec ? rec->getDefinition() : nullptr;
    return !rec || !passByTemporary(*rec) || anyNonTrivialCopy(*rec);
}

/// The constructor that copies a temporary: a constructor that Clang has
/// declared, or an implicit constructor that Clang has not declared.
struct TempCopyCtor {
    enum { None, Declared, ImplicitMove, ImplicitCopy } kind = None;
    const CXXConstructorDecl *ctor = nullptr;
};

/// The constructor that copies a class with `passByTemporary` ("an eligible
/// trivial constructor", [class.temporary]/3). The logic copies with it. All
/// eligible trivial constructors give the members of the copy the same values,
/// so any of them is correct. A constructor that the translation unit declares
/// comes first, because a proof can use its specification: the move
/// constructor, as for NRVO, then the copy constructor. Then come the implicit
/// constructors; the translation unit has them as `Oimplicit_move_ctor` or
/// `Oimplicit_copy_ctor`.
///
/// If no constructor is eligible and trivial, GCC copies the bytes of the class
/// (see `gccPassByTemporary`), and no constructor describes this. The result
/// is then a constructor that is deleted or not eligible. The translation unit
/// has no body for it, so a proof cannot copy the class. If there is no such
/// constructor either, the result is `None`, and cpp2v does not support the
/// class (`supportedCXXRecord`).
///
/// For a dependent class, Clang does not know which constructors are trivial,
/// eligible or implicitly deleted. The result is then only a candidate; each
/// specialization gets its own.
static TempCopyCtor tempCopyCtor(const CXXRecordDecl &decl) {
    const bool dependent = decl.isDependentContext();
    // The first match in the order of preference.
    const CXXConstructorDecl *good[2] = {}, *blocked = nullptr;
    for (auto c : decl.ctors()) {
        if (!c->isCopyOrMoveConstructor())
            continue;
        if (eligibleCopyOrMove(*c)) {
            auto &slot = good[c->isMoveConstructor() ? 0 : 1];
            if (!slot && (dependent || c->isTrivial()))
                slot = c;
        } else if (!blocked)
            blocked = c;
    }
    for (auto c : good)
        if (c)
            return {TempCopyCtor::Declared, c};
    // Clang computes these properties only for a class that is not dependent.
    if (decl.needsImplicitMoveConstructor() &&
        (dependent || (!decl.defaultedMoveConstructorIsDeleted() &&
                       decl.hasTrivialMoveConstructor())))
        return {TempCopyCtor::ImplicitMove};
    if (decl.needsImplicitCopyConstructor() &&
        (dependent || (!decl.defaultedCopyConstructorIsDeleted() &&
                       decl.hasTrivialCopyConstructor())))
        return {TempCopyCtor::ImplicitCopy};
    if (blocked)
        return {TempCopyCtor::Declared, blocked};
    if (decl.needsImplicitCopyConstructor() &&
        decl.defaultedCopyConstructorIsDeleted())
        return {TempCopyCtor::ImplicitCopy};
    return {};
}

/// Whether GCC copies the bytes of this class although each copy or move
/// constructor is eligible and not trivial. An example is a class with a
/// `volatile` member whose class has a constructor template that a copy of the
/// member selects.
static bool copiedWithoutConstructor(const CXXRecordDecl &decl) {
    return decl.isCompleteDefinition() && !decl.isDependentContext() &&
           passByTemporary(decl) &&
           tempCopyCtor(decl).kind == TempCopyCtor::None;
}

/// Print `None` if the class cannot be passed by temporary, else `Some` of
/// the name of the constructor that copies the temporary (`tempCopyCtor`).
///
/// The classes that Clang passes in registers without a trivial constructor
/// (`trivialForCallsOnly`), and the classes that GCC copies without a
/// constructor that we can name (`copiedWithoutConstructor`), are not supported
/// (`supportedCXXRecord`).
static fmt::Formatter &printPassByTemporary(CoqPrinter &print,
                                            const CXXRecordDecl &decl,
                                            ClangPrinter &cprint,
                                            const ASTContext &ctxt) {
    if (!passByTemporary(decl))
        return print.none();
    const auto copy = tempCopyCtor(decl);
    always_assert(copy.kind != TempCopyCtor::None &&
                  "class passed by temporary without a constructor");
    guard::some some(print);
    if (copy.kind == TempCopyCtor::Declared)
        return cprint.printName(print, *copy.ctor);
#if CLANG_VERSION_MAJOR >= 22
    QualType rec =
        ctxt.getTagType(ElaboratedTypeKeyword::None, std::nullopt, &decl, false);
#else
    QualType rec = QualType(decl.getTypeForDecl(), 0);
#endif
    const QualType param =
        copy.kind == TempCopyCtor::ImplicitMove
            ? ctxt.getRValueReferenceType(rec)
            : ctxt.getLValueReferenceType(
                  decl.implicitCopyConstructorHasConstParam() ? rec.withConst()
                                                              : rec);
    guard::ctor _(print, "Nscoped", false);
    cprint.printName(print, decl) << fmt::nbsp;
    guard::ctor n(print, "Nctor", false);
    print.output() << "(";
    cprint.printQualType(print, param, loc::of(decl));
    return print.output() << " :: nil)";
}

static fmt::Formatter &printLayoutType(CoqPrinter &print,
                                       const CXXRecordDecl &decl,
                                       ClangPrinter &cprint) {
    if (decl.isPOD()) {
        print.output() << "POD";
    } else if (decl.isStandardLayout()) {
        print.output() << "Standard";
    } else {
        print.output() << "Unspecified";
    }
    return print.output();
}

static fmt::Formatter &printSizeAlign(const CXXRecordDecl &decl,
                                      const ASTRecordLayout *layout,
                                      CoqPrinter &print, ClangPrinter &cprint) {
    auto size = layout ? layout->getSize().getQuantity() : 0;
    auto align = layout ? layout->getAlignment().getQuantity() : 0;
    return print.output() << size << fmt::nbsp << align;
}

static fmt::Formatter &printSizeAlign(const RecordDecl &decl,
                                      const ASTRecordLayout *layout,
                                      CoqPrinter &print, ClangPrinter &cprint) {
    auto size = layout ? layout->getSize().getQuantity() : 0;
    auto align = layout ? layout->getAlignment().getQuantity() : 0;
    return print.output() << size << fmt::nbsp << align;
}

static fmt::Formatter &printStruct(CoqPrinter &print, const CXXRecordDecl &decl,
                                   ClangPrinter &cprint,
                                   const ASTContext &ctxt) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printStruct", loc::of(decl));
#if 18 <= CLANG_VERSION_MAJOR
    always_assert(decl.getTagKind() == TagTypeKind::Class ||
                  decl.getTagKind() == TagTypeKind::Struct);
#else
    always_assert(decl.getTagKind() == TagTypeKind::TTK_Class ||
                  decl.getTagKind() == TagTypeKind::TTK_Struct);
#endif

    if (!decl.isCompleteDefinition())
        return print.none();

    const auto layout =
        decl.isDependentContext() ? nullptr : &ctxt.getASTRecordLayout(&decl);

    guard::some some(print);
    guard::ctor _(print, "Build_Struct");

    printStructBases(decl, layout, print, cprint) << fmt::line;
    printFields(decl, layout, print, cprint) << fmt::nbsp;
    printStructVirtuals(print, decl, cprint) << fmt::nbsp;
    printStructOverrides(print, decl, cprint) << fmt::nbsp;
    cprint.printDtorName(print, decl) << fmt::nbsp;
    printTriviallyDestructible(print, decl, cprint) << fmt::nbsp;
    printPassByTemporary(print, decl, cprint, ctxt) << fmt::nbsp;
    printDeleteName(print, decl, cprint) << fmt::line;
    printLayoutType(print, decl, cprint) << fmt::nbsp;
    printSizeAlign(decl, layout, print, cprint) << fmt::line;
    return printStructNonPublicBases(decl, print, cprint);
}

/// The access of the paths from a class to its virtual bases.
struct VBaseAccess {
    /// The virtual bases that a path of public steps reaches.
    llvm::SmallPtrSet<const Decl *, 8> pub;
    /// The virtual bases that a path with a non-public step reaches.
    llvm::SmallPtrSet<const Decl *, 8> nonpub;
    /// The pairs (class, all steps so far are public) that the walk visited.
    /// What the walk finds below a class depends only on this pair.
    llvm::SmallPtrSet<const Decl *, 8> seen_pub, seen_nonpub;
};

/// Walk all the paths of base steps from `decl`. `pub` tells if all the
/// steps to `decl` are public.
static void collectVBaseAccess(const CXXRecordDecl &decl, bool pub,
                               VBaseAccess &acc) {
    for (const CXXBaseSpecifier &base : decl.bases()) {
        bool p = pub && base.getAccessSpecifier() == AS_public;
        auto record = base.getType()->getAsCXXRecordDecl();
        always_assert(record && "base is not a class");
        auto key = record->getCanonicalDecl();
        if (base.isVirtual())
            (p ? acc.pub : acc.nonpub).insert(key);
        if (!(p ? acc.seen_pub : acc.seen_nonpub).insert(key).second)
            continue;
        auto def = record->getDefinition();
        always_assert(def && "base class is not complete");
        collectVBaseAccess(*def, p, acc);
    }
}

/// The virtual bases of `decl` in `vbases()` order that `keep` selects.
template <typename F>
static fmt::Formatter &printVBasesIf(const CXXRecordDecl &decl,
                                     CoqPrinter &print, ClangPrinter &cprint,
                                     F keep) {
    return print.list_filter(decl.vbases(), [&](CXXBaseSpecifier base) {
        auto record = base.getType()->getAsCXXRecordDecl();
        always_assert(record && "virtual base is not a class");
        if (!keep(record->getCanonicalDecl()))
            return false;
        cprint.printName(print, record, loc::of(decl));
        return true;
    });
}

/// A class with virtual bases (direct or indirect): its non-virtual part as
/// a `Build_Struct`, then all its virtual bases in initialization order with
/// their offsets in a complete object, then the alignment of the
/// non-virtual part, then the virtual bases that are not public bases, then
/// the virtual bases that are reached along a public and a non-public path.
/// See `VStruct` in `syntax/decl.v`.
static fmt::Formatter &printVStruct(CoqPrinter &print,
                                    const CXXRecordDecl &decl,
                                    ClangPrinter &cprint,
                                    const ASTContext &ctxt) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printVStruct", loc::of(decl));
    always_assert(decl.isCompleteDefinition() && !decl.isDependentContext() &&
                  decl.getNumVBases() > 0);

    const auto layout = &ctxt.getASTRecordLayout(&decl);

    guard::ctor _(print, "Build_VStruct");
    {
        guard::ctor _s(print, "Build_Struct");
        printStructBases(decl, layout, print, cprint, true) << fmt::line;
        printFields(decl, layout, print, cprint) << fmt::nbsp;
        printStructVirtuals(print, decl, cprint) << fmt::nbsp;
        printStructOverrides(print, decl, cprint) << fmt::nbsp;
        cprint.printDtorName(print, decl) << fmt::nbsp;
        printTriviallyDestructible(print, decl, cprint) << fmt::nbsp;
        // A class with a virtual base has no trivial copy or move
        // constructor ([class.copy.ctor]/11), so this prints `None`.
        // `temp_copy_ctor` reads `None` as `NoTempCopy`, so check it.
        always_assert(!passByTemporary(decl) &&
                      "class with virtual bases passed by temporary");
        printPassByTemporary(print, decl, cprint, ctxt) << fmt::nbsp;
        printDeleteName(print, decl, cprint) << fmt::line;
        printLayoutType(print, decl, cprint) << fmt::nbsp;
        printSizeAlign(decl, layout, print, cprint) << fmt::line;
        printStructNonPublicBases(decl, print, cprint, true);
    }
    print.output() << fmt::line;
    // [vbases()] lists every virtual base once, in initialization order
    // (depth-first, left-to-right).
    print.list(decl.vbases(), [&](CXXBaseSpecifier base) {
        auto record = base.getType()->getAsCXXRecordDecl();
        always_assert(record && "virtual base is not a class");
        guard::ctor _b(print, "mkBase");
        cprint.printName(print, record, loc::of(decl)) << fmt::nbsp;
        printLayoutInfo(print,
                        ctxt.toBits(layout->getVBaseClassOffset(record)));
    }) << fmt::nbsp;
    print.output() << layout->getNonVirtualAlignment().getQuantity()
                   << fmt::line;
    VBaseAccess acc;
    collectVBaseAccess(decl, true, acc);
    // [vs_nonpublic_vbases]: no path of public steps reaches them. A
    // virtual base is a public base when one path to it has only public
    // steps ([class.paths]/1: the most accessible path gives its access).
    printVBasesIf(decl, print, cprint,
                  [&](const Decl *d) { return !acc.pub.count(d); })
        << fmt::nbsp;
    // [vs_mixed_access_vbases]: a path of public steps and a path with a
    // non-public step reach them.
    return printVBasesIf(decl, print, cprint, [&](const Decl *d) {
        return acc.pub.count(d) && acc.nonpub.count(d);
    });
}

static fmt::Formatter &printUnion(CoqPrinter &print, const CXXRecordDecl &decl,
                                  ClangPrinter &cprint,
                                  const ASTContext &ctxt) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printUnion", loc::of(decl));
#if 18 <= CLANG_VERSION_MAJOR
    always_assert(decl.getTagKind() == TagTypeKind::Union);
#else
    always_assert(decl.getTagKind() == TagTypeKind::TTK_Union);
#endif

    if (!decl.isCompleteDefinition())
        return print.none();

    const auto layout =
        decl.isDependentContext() ? nullptr : &ctxt.getASTRecordLayout(&decl);

    guard::some some(print);
    guard::ctor _(print, "Build_Union");

    printFields(decl, layout, print, cprint) << fmt::nbsp;
    cprint.printDtorName(print, decl) << fmt::nbsp;
    printTriviallyDestructible(print, decl, cprint) << fmt::nbsp;
    printPassByTemporary(print, decl, cprint, ctxt) << fmt::nbsp;
    printDeleteName(print, decl, cprint) << fmt::line;
    return printSizeAlign(decl, layout, print, cprint);
}

static fmt::Formatter &printCStruct(CoqPrinter &print, const RecordDecl &decl,
                                    ClangPrinter &cprint,
                                    const ASTContext &ctxt) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printCStruct", loc::of(decl));
#if 18 <= CLANG_VERSION_MAJOR
    always_assert(decl.getTagKind() == TagTypeKind::Struct);
#else
    always_assert(decl.getTagKind() == TagTypeKind::TTK_Struct);
#endif

    if (!decl.isCompleteDefinition())
        return print.none();

    const auto layout =
        decl.isDependentContext() ? nullptr : &ctxt.getASTRecordLayout(&decl);

    guard::some some(print);
    guard::ctor _(print, "Build_Struct");

    print.output() << "nil" << fmt::line;
    printFields(decl, layout, print, cprint) << fmt::nbsp;
    print.output() << "nil" << fmt::nbsp;
    print.output() << "nil" << fmt::nbsp;
    print.none() << fmt::nbsp;
    print.boolean(true) << fmt::nbsp;
    // C has no constructors, and a C program cannot see the address of the
    // result object of a call.
    print.none() << fmt::nbsp;
    print.none() << fmt::line;
    print.output() << "POD" << fmt::nbsp;
    printSizeAlign(decl, layout, print, cprint) << fmt::nbsp;
    return print.output() << "nil";
}

static fmt::Formatter &printCUnion(CoqPrinter &print, const RecordDecl &decl,
                                   ClangPrinter &cprint,
                                   const ASTContext &ctxt) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printCUnion", loc::of(decl));
#if 18 <= CLANG_VERSION_MAJOR
    always_assert(decl.getTagKind() == TagTypeKind::Union);
#else
    always_assert(decl.getTagKind() == TagTypeKind::TTK_Union);
#endif

    if (!decl.isCompleteDefinition())
        return print.none();

    const auto layout =
        decl.isDependentContext() ? nullptr : &ctxt.getASTRecordLayout(&decl);

    guard::some some(print);
    guard::ctor _(print, "Build_Union");

    printFields(decl, layout, print, cprint) << fmt::nbsp;
    print.none() << fmt::nbsp;
    print.boolean(true) << fmt::nbsp;
    // C has no constructors, and a C program cannot see the address of the
    // result object of a call.
    print.none() << fmt::nbsp;
    print.none() << fmt::line;
    return printSizeAlign(decl, layout, print, cprint);
}

static const char *supportedRecord(const RecordDecl &decl,
                                   const ASTContext &ctxt) {
    for (auto f : decl.fields()) {
        if (f->isBitField())
            return "bitfields are not supported";
        if (f->isInvalidDecl())
            return "invalid field";
    }
    if (!decl.isCompleteDefinition() || decl.isDependentContext())
        return nullptr;

    // BRiCk's typed object pointers imply natural type alignment, so
    // under-aligned (e.g., packed) fields are printed with [Trealigned],
    // which BRiCk supports for scalar element types only. Check the layout
    // rather than the attribute: byte-only packed records and explicitly
    // aligned packed fields need no wrapper.
    const auto &layout = ctxt.getASTRecordLayout(&decl);
    unsigned index = 0;
    for (auto f : decl.fields()) {
        if (auto under = underAlignedField(*f, index, layout, ctxt))
            if (auto msg = unsupportedUnderAligned(*under))
                return msg;
        ++index;
    }
    return nullptr;
}
/// Whether `decl` is emitted as a `Dvstruct` (see `printVStruct`): a
/// complete, non-dependent class with a virtual base, direct or indirect.
static bool hasVirtualBases(const CXXRecordDecl &decl) {
    return decl.isCompleteDefinition() && !decl.isDependentContext() &&
           decl.getNumVBases() > 0;
}

/// `allow_virtual` selects the checks for `Dvstruct`; a class with virtual
/// bases is otherwise unsupported (e.g. while it is still dependent).
static const char *supportedCXXRecord(const CXXRecordDecl &decl,
                                      const ASTContext &ctxt,
                                      bool allow_virtual) {
    if (!allow_virtual)
        for (auto base : decl.bases()) {
            if (base.isVirtual())
                return "virtual base classes are not supported";
        }
    // `[[clang::trivial_abi]]` makes the callee destroy a by-value parameter
    // before it returns, and lets the object move between caller and callee
    // as its bytes, while BRiCk's `wp_arg` constructs the argument in place
    // and destroys it at the end of the caller's full-expression.
    if (decl.hasAttr<TrivialABIAttr>())
        return "trivial_abi classes are not supported";
    // The same, if the attribute is on the class of a subobject.
    if (trivialForCallsOnly(decl))
        return "classes with a trivial_abi subobject are not supported";
    if (copiedWithoutConstructor(decl))
        return "classes that GCC copies without a trivial constructor are not "
               "supported";
    if (auto msg = supportedRecord(static_cast<const RecordDecl &>(decl), ctxt))
        return msg;
    if (!decl.isCompleteDefinition() || decl.isDependentContext())
        return nullptr;
    if (!allow_virtual && decl.getNumVBases() > 0)
        return "virtual base classes are not supported";

    const auto &layout = ctxt.getASTRecordLayout(&decl);
    const auto recordAlign = ctxt.toBits(layout.getAlignment());
    for (auto base : decl.bases()) {
        if (base.isVirtual())
            continue;
        const auto baseAlign =
            ctxt.getTypeAlign(base.getType().getCanonicalType());
        const auto offset = ctxt.toBits(
            layout.getBaseClassOffset(base.getType()->getAsCXXRecordDecl()));
        if (recordAlign % baseAlign != 0 || offset % baseAlign != 0)
            return "under-aligned base classes are not supported";
    }
    for (auto base : decl.vbases()) {
        const auto baseAlign =
            ctxt.getTypeAlign(base.getType().getCanonicalType());
        const auto offset = ctxt.toBits(
            layout.getVBaseClassOffset(base.getType()->getAsCXXRecordDecl()));
        if (recordAlign % baseAlign != 0 || offset % baseAlign != 0)
            return "under-aligned base classes are not supported";
    }
    return nullptr;
}
static const char *supportedRecord(const CXXRecordDecl &decl,
                                   const ASTContext &ctxt) {
    return supportedCXXRecord(decl, ctxt, false);
}
static const char *supportedVRecord(const CXXRecordDecl &decl,
                                    const ASTContext &ctxt) {
    return supportedCXXRecord(decl, ctxt, true);
}

/// Whether an unsupported record can be exposed as an _opaque_ record:
/// its body is not printed, only its size, alignment, destructor, and
/// <<operator delete>>.
///
/// This is an allowlist. Records were made unsupported to keep unsound
/// facts about their bodies out of the logic, and an opaque record must not
/// bring any back. It qualifies only if the metadata we print is honest
/// without the body: here, a complete, non-dependent, well-formed record
/// that has a bit-field, no virtual base, and no <<trivial_abi>> attribute
/// (also not on the class of a subobject).
/// Records with virtual bases stay unsupported: their size as a base-class
/// subobject differs from their <<sizeof>>. <<trivial_abi>> stays unsupported
/// because it changes argument lifetime even when the body is hidden (see
/// [supportedRecord]). Under-aligned fields and bases may stay opaque:
/// their unsupported layout is hidden by the opaque record.
static bool opaqueRecord(const CXXRecordDecl &decl) {
    if (!decl.isCompleteDefinition() || decl.isDependentContext() ||
        decl.isInvalidDecl() || decl.getNumVBases() != 0 ||
        decl.hasAttr<TrivialABIAttr>() || trivialForCallsOnly(decl) ||
        copiedWithoutConstructor(decl))
        return false;
    bool bitfield = false;
    for (auto f : decl.fields()) {
        if (!f || f->isInvalidDecl())
            return false;
        bitfield |= f->isBitField();
    }
    return bitfield;
}

static unsigned bitWidth(const FieldDecl &field, const ASTContext &ctxt) {
#if 20 <= CLANG_VERSION_MAJOR
    return field.getBitWidthValue();
#else
    return field.getBitWidthValue(ctxt);
#endif
}

/// Whether BRiCk models accesses to the named bit-field [field]: it is not
/// `mutable` (a `mutable` field would share its memory location with
/// `const` ones), it has a possibly cv-qualified standard signed or
/// unsigned integer type, and it is no wider than that type (wider
/// bit-fields have padding bits). This excludes `bool`, enumerations,
/// extended integer types, plain `char` (whose values BRiCk represents with
/// [Vchar], not [Vint]) and the other character types.
static bool supportedBitField(const FieldDecl &field, const ASTContext &ctxt) {
    if (field.isMutable())
        return false;
    auto bt = field.getType().getCanonicalType()->getAs<BuiltinType>();
    if (!bt)
        return false;
    switch (bt->getKind()) {
    case BuiltinType::SChar:
    case BuiltinType::UChar:
    case BuiltinType::Short:
    case BuiltinType::UShort:
    case BuiltinType::Int:
    case BuiltinType::UInt:
    case BuiltinType::Long:
    case BuiltinType::ULong:
    case BuiltinType::LongLong:
    case BuiltinType::ULongLong:
        return bitWidth(field, ctxt) <= ctxt.getTypeSize(field.getType());
    default:
        return false;
    }
}

/// Print [o_bitfields]: the supported bit-fields of [decl], each with its
/// [BitfieldInfo] (see syntax/translation_unit.v).
///
/// A memory location ("run") is a maximal sequence of adjacent bit-fields of
/// nonzero width ([intro.memory]/3); a zero-width bit-field or any other
/// member ends it. Unnamed bit-fields belong to their run but get no entry.
/// A run is named after its first named bit-field, and gets entries only if
/// all of its named bit-fields are supported (see [supportedBitField]).
///
/// Bit-fields of unions get no entries. Neither does a run that starts the
/// record when the record has a non-empty base: whether it continues a run
/// of the base is not settled here, so we leave it out.
static fmt::Formatter &printBitFields(CoqPrinter &print,
                                      const CXXRecordDecl &decl,
                                      ClangPrinter &cprint,
                                      const ASTContext &ctxt) {
    // (field, first named field of its run)
    std::vector<std::pair<const FieldDecl *, const FieldDecl *>> entries;
    if (!decl.isUnion()) {
        bool afterBase = false;
        for (auto base : decl.bases()) {
            auto rd = base.getType()->getAsCXXRecordDecl();
            if (!rd || !rd->isEmpty())
                afterBase = true;
        }

        std::vector<const FieldDecl *> run;
        bool runSupported = true;
        auto endRun = [&]() {
            if (runSupported) {
                const FieldDecl *head = nullptr;
                for (auto f : run) {
                    if (!f->getIdentifier())
                        continue;
                    if (!head)
                        head = f;
                    entries.emplace_back(f, head);
                }
            }
            run.clear();
            runSupported = true;
        };

        bool first = true;
        for (auto f : decl.fields()) {
            if (f->isBitField() && bitWidth(*f, ctxt) != 0) {
                if (run.empty() && first && afterBase)
                    runSupported = false;
                if (f->getIdentifier() && !supportedBitField(*f, ctxt))
                    runSupported = false;
                run.push_back(f);
            } else {
                endRun();
            }
            first = false;
        }
        endRun();
    }

    return print.list(entries, [&](auto entry) {
        auto field = entry.first;
        guard::tuple _(print);
        print.str(field->getName()) << fmt::tuple_sep;
        guard::ctor _2(print, "Build_BitfieldInfo", false);
        print.str(entry.second->getName()) << fmt::nbsp;
        print.output() << bitWidth(*field, ctxt) << fmt::nbsp
                       << (field->getType()->isSignedIntegerType() ? "Signed"
                                                                   : "Unsigned")
                       << fmt::nbsp;
        cprint.printQualType(print, field->getType(), loc::of(field));
    });
}

static bool printOpaqueRecord(CoqPrinter &print, const CXXRecordDecl &decl,
                              ClangPrinter &cprint, const ASTContext &ctxt,
                              const char *msg) {
    if (!opaqueRecord(decl))
        return false;
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printOpaqueRecord", loc::of(decl));

    const auto &layout = ctxt.getASTRecordLayout(&decl);

    guard::ctor _(print, "Dopaque");
    cprint.printName(print, decl) << fmt::nbsp;
    guard::ctor _2(print, "Build_Opaque");
    printSizeAlign(decl, &layout, print, cprint) << fmt::nbsp;
    cprint.printDtorName(print, decl) << fmt::nbsp;
    printTriviallyDestructible(print, decl, cprint) << fmt::nbsp;
    printPassByTemporary(print, decl, cprint, ctxt) << fmt::nbsp;
    printDeleteName(print, decl, cprint) << fmt::nbsp;
    print.str(msg) << fmt::nbsp;
    printBitFields(print, decl, cprint, ctxt);
    return true;
}

} // namespace

std::optional<uint64_t> realignedFieldAlign(const ASTContext &ctxt,
                                            const FieldDecl &field) {
    auto rd = field.getParent();
    if (!rd || !rd->isCompleteDefinition() || rd->isDependentContext() ||
        rd->isInvalidDecl() || field.isBitField())
        return std::nullopt;
    const auto &layout = ctxt.getASTRecordLayout(rd);
    auto under = underAlignedField(field, field.getFieldIndex(), layout, ctxt);
    if (!under || unsupportedUnderAligned(*under))
        return std::nullopt;
    return ctxt.toCharUnitsFromBits(under->align).getQuantity();
}

bool printsRecordBody(const ASTContext &ctxt, const CXXRecordDecl &decl) {
    if (supportedRecord(decl, ctxt))
        return false;
    // C++26 permits more than one member with the name <<_>>. The parser
    // ([record_or_dup_fields] in parser.v) makes such a class unsupported.
    llvm::SmallPtrSet<const IdentifierInfo *, 8> names;
    for (auto f : decl.fields())
        if (auto id = f->getIdentifier(); id && !names.insert(id).second)
            return false;
    return true;
}

static const DeclPrinter Dstruct("Dstruct", "Dtemplated_struct", printStruct,
                                 supportedRecord, printOpaqueRecord);
// There is no templated form: a dependent class is never a [Dvstruct].
static const DeclPrinter Dvstruct("Dvstruct", "Dtemplated_unsupported",
                                  printVStruct, supportedVRecord);
static const DeclPrinter Dunion("Dunion", "Dtemplated_union", printUnion,
                                supportedRecord, printOpaqueRecord);
static const DeclPrinter Drecord_struct("Dstruct", "Dtemplated_struct",
                                        printCStruct, supportedRecord);
static const DeclPrinter Drecord_union("Dunion", "Dtemplated_union",
                                       printCUnion, supportedRecord);

// Functions
namespace {
static fmt::Formatter &printFunctionParams(CoqPrinter &print,
                                           const FunctionDecl &decl,
                                           ClangPrinter &cprint) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printFunctionParams", loc::of(decl));
    auto loc = loc::of(decl);
    return print.list(decl.parameters(), [&](auto *param) {
        guard::tuple _(print);
        cprint.printParamName(print, param) << fmt::tuple_sep;
        cprint.printQualType(print, param->getType(), loc);
    });
}

/// A union's defaulted copy/move constructors and assignment operators
/// copy the object representation of the source ([class.copy.ctor]/14,
/// [class.copy.assign]/13). Clang's AST does not express this copy: the
/// generated body is empty (constructors) or `return *this;` (assignment
/// operators), because clang's code generator performs the copy at the call
/// site. Printing that body would make the copy a no-op, so these members
/// are printed as `Defaulted` and the logic gives them their meaning.
static bool isDefaultedUnionCopyOrMove(const CXXMethodDecl &decl) {
    if (!decl.isDefaulted() || !decl.getParent()->isUnion())
        return false;
    if (auto d = dyn_cast<CXXConstructorDecl>(&decl))
        return d->isCopyOrMoveConstructor();
    return decl.isCopyAssignmentOperator() || decl.isMoveAssignmentOperator();
}

/// The logic copies the active member's `sizeof` bytes. A
/// `[[no_unique_address]]` member may be larger than the union's data
/// size, and an enclosing object can place other subobjects in the
/// difference; clang then copies only the data size. Such unions get no
/// body, so neither the AST's no-op nor the logic's copy applies.
static bool hasPotentiallyOverlappingField(const CXXRecordDecl &decl) {
    for (auto f : decl.fields())
        if (f->isPotentiallyOverlapping())
            return true;
    return false;
}

/// Whether an object of type `type` is `const` or has a `const`
/// subobject: an array element, a base class subobject or a member, at any
/// depth ([basic.type.qualifier]/1). A member of class type is searched
/// also when it is `mutable`: its own members can be `const`.
static bool hasConstSubobject(QualType type) {
    type = type.getCanonicalType();
    if (type.isConstQualified())
        return true;
    // The qualifiers of a canonical array type are on its element type.
    if (auto array = dyn_cast<ArrayType>(type))
        return hasConstSubobject(array->getElementType());
    if (auto record = type->getAsCXXRecordDecl()) {
        if (!record->hasDefinition())
            return false;
        for (auto &base : record->bases())
            if (hasConstSubobject(base.getType()))
                return true;
        for (auto field : record->fields())
            if (hasConstSubobject(field->getType()))
                return true;
    }
    return false;
}

/// The logic gives the destination one ownership for all the bytes of the
/// copied member: `const` ownership if the type of the member is `const`,
/// and mutable ownership otherwise. Mutable ownership permits a write, and
/// a write to a const object is undefined behavior ([dcl.type.cv]/4). So
/// the logic cannot describe a member that is not `const` but has a `const`
/// subobject (an array of `const` elements, or a class with `const`
/// members). Such unions get no body.
static bool hasFieldWithNestedConst(const CXXRecordDecl &decl) {
    for (auto f : decl.fields()) {
        auto type = f->getType().getCanonicalType();
        // An array of `const` elements is not `const` in the logic: the
        // qualifier is on its element type.
        bool is_const = !isa<ArrayType>(type) && type.isConstQualified();
        if (!is_const && hasConstSubobject(type))
            return true;
    }
    return false;
}

/// Print the body of a defaulted special member that clang did not define.
/// cpp2v tries to define every such member at the end of the translation
/// unit (see `ToCoqConsumer::defineDeferredDefaults`), so its definition is
/// ill-formed here, or cpp2v did not try it (for example, in a class that is
/// local to a function).  `Defaulted` has the meaning of the definition, so
/// print no body.  Two exceptions keep `Defaulted`:
/// - A trivial member.  Its definition is always well-formed.  Clang never
///   defines a trivial default constructor or destructor, even when the
///   program uses it, and the semantics needs the `Defaulted` body of a
///   destructor to destroy an object.
/// - A member in a template.  It has no definition yet, and `Defaulted` only
///   says that it is defaulted.
static fmt::Formatter &printUndefinedDefault(CoqPrinter &print,
                                             const FunctionDecl &decl) {
    if (decl.isTrivial() || decl.isDependentContext())
        return print.output() << "(Some Defaulted)";
    return print.none();
}

/// Print the body of a union's defaulted copy/move operation.  The checks of
/// the members come first, so that they also apply to a trivial operation
/// that clang did not define.
static fmt::Formatter &printDefaultedUnionCopyOrMove(CoqPrinter &print,
                                                     const CXXMethodDecl &decl,
                                                     ClangPrinter &cprint) {
    if (hasPotentiallyOverlappingField(*decl.getParent())) {
        unsupported(cprint, loc::of(decl),
                    "copy/move of a union with a [[no_unique_address]] member");
        return print.none();
    }
    if (hasFieldWithNestedConst(*decl.getParent())) {
        unsupported(cprint, loc::of(decl),
                    "copy/move of a union with a member that is not const "
                    "but has a const subobject");
        return print.none();
    }
    if (!decl.hasBody())
        return printUndefinedDefault(print, decl);
    return print.output() << "(Some Defaulted)";
}

static llvm::StringRef orDefaultBodyCtorName(const FunctionDecl &decl) {
    return decl.isImplicit() || decl.isDefaulted() ? "CompilerProvided"
                                                   : "UserDefined";
}

static fmt::Formatter &printFunction(CoqPrinter &print,
                                     const FunctionDecl &decl,
                                     ClangPrinter &cprint, const ASTContext &) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printFunction", loc::of(decl));
    guard::ctor _(print, "Build_Func");
    cprint.printValueQualType(print, decl.getReturnType(), loc::of(decl))
        << fmt::line;
    printFunctionParams(print, decl, cprint) << fmt::nbsp;
    cprint.printCallingConv(print, decl) << fmt::nbsp;
    cprint.printVariadic(print, decl.isVariadic()) << fmt::nbsp;
    cprint.printExceptionSpec(print, decl) << fmt::nbsp;
    cprint.printAttrs(print, decl) << fmt::line;
    if (auto body = decl.getBody()) {
        guard::some some(print, false);
        guard::ctor _(print, "Impl", false);
        return cprint.printFunctionBody(print, decl, body);
    } else if (decl.getBuiltinID() != Builtin::ID::NotBuiltin) {
        guard::some some(print, false);
        guard::ctor _(print, "Builtin", false);
        return print.str(
            cprint.getContext().BuiltinInfo.getName(decl.getBuiltinID()));
    } else {
        return print.none();
    }
}

/// Whether [decl] has a twin: another non-template member function of its
/// class with the same name, qualifiers and parameter types, where one of
/// the two has a trailing requires-clause. Such functions differ only by
/// their constraints (two destructors always do), and BRiCk names do not
/// record constraints, so cpp2v prints both under one name. Overload
/// resolution (or destructor selection) chooses between them, so the body
/// of neither belongs to the name: cpp2v prints no body for either.
///
/// The rule does not evaluate the constraints, because their satisfaction
/// can depend on the translation unit (for example on whether a type is
/// complete), and translation units that link must agree on the name.
static bool hasTwin(const CXXMethodDecl &decl) {
    if (decl.isDependentContext())
        return false;
    auto &ctx = decl.getASTContext();
    auto canon = decl.getCanonicalDecl();
    bool constrained = bool(decl.getTrailingRequiresClause());
    for (auto d : decl.getParent()->decls()) {
        auto m = dyn_cast<CXXMethodDecl>(d);
        if (not m or m->getCanonicalDecl() == canon or
            m->getDeclName() != decl.getDeclName() or
            m->param_size() != decl.param_size() or
            m->isVariadic() != decl.isVariadic() or
            m->getMethodQualifiers() != decl.getMethodQualifiers() or
            m->getRefQualifier() != decl.getRefQualifier() or
            m->isExplicitObjectMemberFunction() !=
                decl.isExplicitObjectMemberFunction())
            continue;
        if (not constrained and not m->getTrailingRequiresClause())
            continue;
        // Compare canonical parameter types: like BRiCk names, they drop
        // top-level qualifiers and adjust arrays and functions to pointers.
        bool same = true;
        for (unsigned i = 0; i < m->param_size(); ++i)
            same = same and
                   ctx.getCanonicalParamType(m->getParamDecl(i)->getType()) ==
                       ctx.getCanonicalParamType(
                           decl.getParamDecl(i)->getType());
        if (same)
            return true;
    }
    return false;
}

/// The body of the static invoker [decl] of a lambda without captures.
///
/// The conversion of the closure to a function pointer returns a pointer
/// to the invoker, which "has the same effect as invoking the closure
/// type's function call operator on a default-constructed instance of the
/// closure type" (<https://eel.is/c++draft/expr.prim.lambda.closure#11>).
/// Clang's AST has an empty block as the body of the invoker (a dummy from
/// [Sema::DefineImplicitLambdaToFunctionPointerConversion]); code
/// generation emits the call. An empty body in the BRiCk AST would say that
/// a call through the function pointer does nothing, or, if the invoker has
/// a result, that the function ends without a <<return>>.
///
/// cpp2v prints the call, as it prints <<[](int n) { ... }(x)>> (see
/// [PrintExpr::VisitCXXOperatorCallExpr]): the object is an [Elambda]
/// without captures, and each parameter of the invoker is an argument. If
/// it cannot forward a parameter or the result (see
/// [UnforwardableLambdaInvoker]), the body is [Sunsupported].
static fmt::Formatter &printLambdaInvokerBody(CoqPrinter &print,
                                              const CXXMethodDecl &decl,
                                              ClangPrinter &cprint) {
    auto loc = loc::of(decl);
    auto callop = LambdaInvokerCallOperator(decl);
    if (auto why = UnforwardableLambdaInvoker(decl)) {
        auto msg = std::string("static invoker of a lambda: ") + why;
        unsupported(cprint, loc, msg);
        guard::ctor _(print, "Sunsupported", false);
        return print.str(msg);
    }
    guard::ctor seq(print, "Sseq");
    guard::list stmts(print);
    {
        guard::ctor stmt(print, decl.getReturnType()->isVoidType()
                                    ? "Sexpr"
                                    : "Sreturn_val");
        guard::ctor clean(print, "Eandclean");
        guard::ctor call(print, "Eoperator_member_call");
        cprint.printOverloadableOperator(print, OO_Call, loc) << fmt::nbsp;
        cprint.printName(print, *callop) << fmt::nbsp;
        print.output() << "Direct" << fmt::nbsp;
        cprint.printQualType(print, callop->getType(), loc::of(callop))
            << fmt::nbsp;
        guard::list args(print);
        {
            // The object: a closure without captures. The call operator is
            // const unless the lambda is mutable.
            auto obj = callop->getThisType()->getPointeeType();
            const bool cast = obj.hasLocalQualifiers();
            if (cast) {
                print.ctor("Ecast");
                {
                    guard::ctor noop(print, "Cnoop", false);
                    guard::ctor ref(print, "Tref", false);
                    cprint.printQualType(print, obj, loc);
                }
                print.output() << fmt::nbsp;
            }
            {
                guard::ctor temp(print, "Ematerialize_temp");
                {
                    guard::ctor lambda(print, "Elambda", false);
                    cprint.printName(print, *decl.getParent()) << fmt::nbsp;
                    print.output() << "nil";
                }
                print.output() << fmt::nbsp << "Lvalue";
            }
            if (cast)
                print.end_ctor();
        }
        print.cons();
        for (auto param : decl.parameters()) {
            auto ty = param->getType();
            auto var = [&]() {
                guard::ctor _(print, "Evar", false);
                cprint.printParamName(print, param) << fmt::nbsp;
                cprint.printQualType(print, ty, loc::of(param));
            };
            if (ty->isLValueReferenceType()) {
                var();
            } else if (ty->isRValueReferenceType()) {
                // As <<static_cast<T&&>(param)>>.
                guard::ctor _(print, "Estatic_cast", false);
                {
                    guard::ctor noop(print, "Cnoop", false);
                    guard::ctor ref(print, "Trv_ref", false);
                    cprint.printQualType(print, ty->getPointeeType(),
                                         loc::of(param));
                }
                print.output() << fmt::nbsp;
                cprint.printQualType(print, ty, loc::of(param)) << fmt::nbsp;
                var();
            } else {
                guard::ctor _(print, "Ecast", false);
                print.output() << "Cl2r" << fmt::nbsp;
                var();
            }
            print.cons();
        }
    }
    print.cons();
    return print.output();
}

static fmt::Formatter &printMethod(CoqPrinter &print, const CXXMethodDecl &decl,
                                   ClangPrinter &cprint, const ASTContext &) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printMethod", loc::of(decl));

    // A function with an explicit object parameter (C++23) has no <<this>>, and
    // its type, like that of a static member function, is the type of an
    // ordinary function whose first parameter is the object ([dcl.fct]/6,
    // [expr.unary.op]/3).
    print.output() << fmt::BOOL(!decl.isImplicitObjectMemberFunction())
                   << fmt::nbsp;

    guard::ctor _(print, "Build_Method");
    cprint.printValueQualType(print, decl.getReturnType(), loc::of(decl))
        << fmt::nbsp;
    printClassName(print, decl.getParent(), cprint, loc::of(decl)) << fmt::nbsp;
    cprint.printQualifier(print, decl.isConst(), decl.isVolatile())
        << fmt::nbsp;
    printFunctionParams(print, decl, cprint) << fmt::nbsp;
    cprint.printCallingConv(print, decl) << fmt::nbsp;
    cprint.printVariadic(print, decl.isVariadic()) << fmt::nbsp;
    cprint.printExceptionSpec(print, decl) << fmt::nbsp;
    if (gccMisreadsCaptures(decl)) {
        guard::ctor _(print, "cons", false);
        print.output() << "attr.Gcc_misreads_captures" << fmt::nbsp;
        cprint.printAttrs(print, decl);
    } else
        cprint.printAttrs(print, decl);
    print.output() << fmt::nbsp;
    if (hasTwin(decl)) {
        return print.none();
    } else if (isDefaultedUnionCopyOrMove(decl)) {
        return printDefaultedUnionCopyOrMove(print, decl, cprint);
    } else if (auto body = decl.getBody()) {
        guard::some some(print);
        guard::ctor _(print, orDefaultBodyCtorName(decl));
        // An invoker with a parameter of a variably modified type is
        // unsupported in [printFunctionBody], as each implicit function.
        if (decl.isLambdaStaticInvoker() and
            ClangPrinter::paramVlaBounds(decl).empty())
            return printLambdaInvokerBody(print, decl, cprint);
        return cprint.printFunctionBody(print, decl, body);
    } else if (decl.isDefaulted() || isImplicitSpecialMethod(decl)) {
        return printUndefinedDefault(print, decl);
    } else {
        return print.none();
    }
}

// NOTE: We make implicit initialization explicit, and we resepect
// initialization order.
static ref<IdentifierInfo>
printIndirectFieldChain(const CXXConstructorDecl &ctor,
                        const IndirectFieldDecl &decl, CoqPrinter &print,
                        ClangPrinter &cprint) {
    auto fatal = [&](StringRef msg)
                     NORETURN { ::fatal(cprint, loc::of(decl), msg); };
    guard::list _(print);
    for (auto nd : decl.chain()) {
        if (auto id = nd->getIdentifier())
            return ref{*id};
        else if (auto fd = dyn_cast<FieldDecl>(nd)) {
            guard::tuple _(print);
            cprint.printFieldName(print, *fd, loc::of(decl)) << fmt::tuple_sep;
            printClassName(print, fd->getType(), cprint, loc::of(decl));
        } else
            fatal("non-field in indirect field chain");
        print.cons();
    }
    fatal("no named field in indirect field chain");
}

static fmt::Formatter &printInitPath(const CXXConstructorDecl &decl,
                                     const CXXCtorInitializer &init,
                                     CoqPrinter &print, ClangPrinter &cprint) {
    auto fatal = [&](StringRef msg)
                     NORETURN { ::fatal(cprint, loc::of(decl), msg); };
    if (init.isMemberInitializer()) {
        auto fd = init.getMember();
        always_assert(fd && "member initializer without member");
        guard::ctor _(print, "InitField", false);
        return cprint.printFieldName(print, *fd, loc::of(decl));
    } else if (init.isBaseInitializer()) {
        // TODO: [getBaseClass] might return
        guard::ctor _(print, "@InitBase", false);
        return printClassName(print, init.getBaseClass(), cprint,
                              loc::of(decl));
    } else if (init.isIndirectMemberInitializer()) {
        auto fd = init.getIndirectMember();
        if (!fd)
            fatal("indirect field initializer without field");
        guard::ctor _1(print, "@InitIndirect", false);
        auto id = printIndirectFieldChain(decl, *fd, print, cprint);
        print.output() << fmt::nbsp;
        guard::ctor _2(print, "field_name.Id", false);
        return print.str(id->getName());
    } else if (init.isDelegatingInitializer())
        return print.output() << "InitThis";
    else
        fatal("initializer path of unknown type");
}

/// A constructor whose parameter types have array bounds to evaluate (see
/// `ClangPrinter::paramVlaBounds`): clang evaluates them before the member
/// initializers, where the logic has no place for them, so the initializers
/// are unsupported, like the body (see `ClangPrinter::printFunctionBody`).
static constexpr const char *vla_param_ctor_init =
    "member initializer of a constructor with a parameter of a variably "
    "modified type";

static fmt::Formatter &printInitializer(const CXXConstructorDecl &ctor,
                                        const CXXCtorInitializer &init,
                                        CoqPrinter &print, ClangPrinter &cprint,
                                        bool vla_params) {
    auto e = init.getInit();
    if (!e)
        fatal(cprint, loc::of(ctor), "initializer without expression");
    guard::ctor _(print, "Build_Initializer");
    printInitPath(ctor, init, print, cprint) << fmt::nbsp;
    if (vla_params) {
        guard::ctor _{print, "Eunsupported"};
        print.str(vla_param_ctor_init) << fmt::nbsp;
        return cprint.printQualType(print, e->getType(), loc::of(ctor));
    }
    if (print.templates()) {
        guard::ctor _{print, "Einitializing_type"};
        auto print_type = [&]() -> fmt::Formatter & {
            if (auto fd = init.getAnyMember())
                return cprint.printQualType(print, fd->getType(), loc::of(ctor));
            if (auto tsi = init.getTypeSourceInfo())
                // Base class or, for a delegating initializer, the class itself.
                return cprint.printType(print, *tsi->getType(), loc::of(ctor));
            guard::ctor _{print, "Tunsupported"};
            return print.str(
                "initializer without member or type source information");
        };
        print_type() << fmt::nbsp;
        if (auto fd = init.getAnyMember()) {
            OpaqueNames names;
            return cprint.printMemberInitAt(print, e, *fd, names);
        }
        return cprint.printExpr(print, e);
    } else if (auto fd = init.getMember()) {
        // An under-aligned array field (see [ClangPrinter::realignedInit]).
        return cprint.printFieldInit(
            print, e, *fd, realignedFieldAlign(cprint.getContext(), *fd));
    } else if (auto fd = init.getAnyMember()) {
        // A member of an anonymous struct or union.
        OpaqueNames names;
        return cprint.printMemberInitAt(print, e, *fd, names);
    } else {
        return cprint.printExpr(print, e);
    }
}

static fmt::Formatter &printInitializerList(CoqPrinter &print,
                                            const CXXConstructorDecl &decl,
                                            ClangPrinter &cprint) {
    // The order here is corrrect with respect to initalization order.
    bool vla_params = !ClangPrinter::paramVlaBounds(decl).empty();
    return print.list(decl.inits(), [&](auto init) {
        if (init)
            printInitializer(decl, *init, print, cprint, vla_params);
        else
            fatal(cprint, loc::of(decl), "null initializer");
    });
}

static fmt::Formatter &printConstructor(CoqPrinter &print,
                                        const CXXConstructorDecl &decl,
                                        ClangPrinter &cprint,
                                        const ASTContext &) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printConstructor", loc::of(decl));
    guard::ctor _(print, "Build_Ctor");
    printClassName(print, decl.getParent(), cprint, loc::of(decl)) << fmt::nbsp;
    printFunctionParams(print, decl, cprint) << fmt::nbsp;
    cprint.printCallingConv(print, decl) << fmt::nbsp;
    cprint.printVariadic(print, decl.isVariadic()) << fmt::nbsp;
    cprint.printExceptionSpec(print, decl) << fmt::nbsp;
    if (hasTwin(decl)) {
        return print.none();
    } else if (isDefaultedUnionCopyOrMove(decl)) {
        return printDefaultedUnionCopyOrMove(print, decl, cprint);
    } else if (auto body = decl.getBody()) {
        guard::some s(print);
        guard::ctor od(print, orDefaultBodyCtorName(decl));
        guard::tuple _(print);
        printInitializerList(print, decl, cprint) << fmt::tuple_sep;
        return cprint.printFunctionBody(print, decl, body);
    } else if (decl.isDefaulted() || isImplicitSpecialMethod(decl)) {
        return printUndefinedDefault(print, decl);
    } else {
        return print.none();
    }
}

/// clang gives every implicit or defaulted destructor that it defines an
/// empty body (see `Sema::DefineImplicitDestructor`), leaving the
/// destruction of members and bases to code generation. Such destructors are
/// printed as `Defaulted`, whose semantics destroys members and bases, so the
/// logic need not relate `Defaulted` declarations to `CompilerProvided`
/// definitions. Any other body is unexpected and unsupported.
static fmt::Formatter &printCompilerProvidedDtorBody(CoqPrinter &print,
                                                     const CXXDestructorDecl &decl,
                                                     const Stmt &body,
                                                     ClangPrinter &cprint) {
    if (auto cs = dyn_cast<CompoundStmt>(&body); cs && cs->body_empty())
        return print.output() << "(Some Defaulted)";
    unsupported(cprint, loc::of(decl),
                "compiler-provided destructor with a non-empty body");
    return print.none();
}

static fmt::Formatter &printDestructor(CoqPrinter &print,
                                       const CXXDestructorDecl &decl,
                                       ClangPrinter &cprint,
                                       const ASTContext &) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printDestructor", loc::of(decl));

    guard::ctor _(print, "Build_Dtor");
    printClassName(print, decl.getParent(), cprint, loc::of(decl)) << fmt::nbsp;
    cprint.printCallingConv(print, decl) << fmt::nbsp;
    cprint.printExceptionSpec(print, decl) << fmt::nbsp;
    if (hasTwin(decl)) {
        return print.none();
    } else if (auto body = decl.getBody()) {
        if (decl.isImplicit() || decl.isDefaulted())
            return printCompilerProvidedDtorBody(print, decl, *body, cprint);
        guard::some some(print);
        guard::ctor _(print, "UserDefined");
        return cprint.printStmt(print, body);
    } else if (decl.isDefaulted() || isImplicitSpecialMethod(decl)) {
        return printUndefinedDefault(print, decl);
    } else {
        return print.none();
    }
}
} // namespace

// Clang may place a parameter of an under-aligned typedef type at an address
// aligned only to the typedef (<<alloca i32, align 1>> at -O0). BRiCk models
// an object at a scalar typedef's alignment (see [modelTypeAlign]), so only
// other types, whose parameter objects BRiCk cannot model, are rejected.
template <typename T>
static const char *supportedFunction(const T &decl, const ASTContext &ctxt) {
    for (auto param : decl.parameters()) {
        const auto ty = param->getType();
        if (ty->isDependentType() || ty->isIncompleteType())
            continue;
        if (ctxt.toBits(ctxt.getDeclAlign(param)) < modelTypeAlign(ctxt, ty))
            return "under-aligned parameters are not supported";
        // A by-value parameter lives at the ABI's alignment, which Clang
        // trusts in its function rather than that of an over-aligned typedef
        // (see [unsafeVar]), while BRiCk would type the parameter object at
        // the typedef's alignment.
        if (printedTypeAlign(ctxt, ty) >
            printedTypeAlign(ctxt, ty.getCanonicalType()))
            return "parameters of over-aligned types are not supported";
    }
    if (hasUnderAlignedReference(ctxt, decl))
        return "references to under-aligned types are not supported as "
               "parameters or results";
    return nullptr;
}

static const DeclPrinter Dfunction("Dfunction", "Dtemplated_function",
                                   printFunction,
                                   supportedFunction<FunctionDecl>);
static const DeclPrinter Dmethod("Dmethod", "Dtemplated_method", printMethod,
                                 supportedFunction<CXXMethodDecl>);
static const DeclPrinter Dconstructor("Dconstructor", "Dtemplated_constructor",
                                      printConstructor,
                                      supportedFunction<CXXConstructorDecl>);
static const DeclPrinter Ddestructor("Ddestructor", "Dtemplated_destructor",
                                     printDestructor);

// Variables
namespace {
static fmt::Formatter &printVar(CoqPrinter &print, const VarDecl &decl,
                                ClangPrinter &cprint, const ASTContext &) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printVar", loc::of(decl));

    // TODO handling of [constexpr] needs to be improved.
    cprint.printVarType(print, decl) << fmt::nbsp;
    // <<extern const int x = 1;>> is a definition, handled below.
    if (decl.hasExternalStorage() && !decl.getInit()) {
        return print.output() << "global_init.Extern";
    } else if (dyn_cast<FunctionDecl>(decl.getDeclContext())) {
        return print.output() << "global_init.Delayed";
    } else if (auto e = decl.getAnyInitializer()) {
        // [getAnyInitializer] also finds the in-class initializer of a static
        // data member that is defined out of its class (<<const int S::N;>>).
        // Program startup (planned in BRiCk#640) must not zero-initialize it.
        guard::ctor _(print, "global_init.Init");
        // A <<thread_local>> structured binding at namespace scope has one
        // hidden variable for each thread, and this form means one. The same
        // applies to the implicit variables that Clang makes to hold the
        // bindings of a tuple-like type. With static storage duration, the
        // form is right.
        if (decl.getTLSKind() != VarDecl::TLS_None &&
            (isa<DecompositionDecl>(decl) || decl.isImplicit()))
            return cprint.printUnsupportedBindingInit(print, decl);
        ClangPrinter::InitializedVar var(cprint, decl, e);
        return cprint.printInitAt(print, e, decl.getType());
    } else if (decl.getTemplateSpecializationKind() ==
               TemplateSpecializationKind::TSK_ImplicitInstantiation) {
        return print.output() << "global_init.ImplicitInit";
    } else if (decl.isThisDeclarationADefinition() == VarDecl::DeclarationOnly)
        // For example, a static data member that is declared in its class
        // and defined in a different translation unit. [global_init.NoInit]
        // is only for a definition, which is zero-initialized
        // ([basic.start.static]).
        return print.output() << "global_init.Extern";
    else
        return print.output() << "global_init.NoInit";
}
} // namespace
static const DeclPrinter Dvariable("Dvariable", "Dtemplated_variable", printVar,
                                   DeclPrinter<VarDecl>::alwaysValid);

// Enumerations
namespace {

static fmt::Formatter &printEnum(CoqPrinter &print, const EnumDecl &decl,
                                 ClangPrinter &cprint, const ASTContext &) {
    auto loc = loc::of(decl);
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printEnum", loc);

    cprint.printQualType(print, decl.getIntegerType(), loc::of(decl))
        << fmt::nbsp;
    // TODO: Tidy up enumeration constants. We might emit their values
    // here as well, rather than as separate declarations.
    auto printConst = [&](EnumConstantDecl *c) {
        cprint.printUnqualifiedName(print, c, loc);
    };
    print.list(decl.enumerators(), printConst) << fmt::nbsp;
    // The range of the values of the enumeration
    // (https://eel.is/c++draft/dcl.enum#8): [None] if the underlying type
    // is fixed, otherwise the bit counts that [enum_range_of_bits] takes.
    // In a dependent enumeration, Clang does not compute the bit counts:
    // they stay 0, which gives the smallest range.
    if (decl.isFixed())
        return print.none();
    return print.output() << "(Some (" << decl.getNumPositiveBits() << "%N, "
                          << decl.getNumNegativeBits() << "%N))";
}

/// Types that BRiCk represents using [Tchar_]
static bool isBRiCkCharacterType(const BuiltinType &type) {
    switch (type.getKind()) {
    case BuiltinType::Kind::Char_S:
    case BuiltinType::Kind::Char_U:
    case BuiltinType::Kind::WChar_S:
    case BuiltinType::Kind::WChar_U:
    case BuiltinType::Kind::Char16:
    case BuiltinType::Kind::Char8:
    case BuiltinType::Kind::Char32:
        return true;
    default:
        return false;
    }
}

static uint64_t toBRiCkCharacter(size_t bitsize, int64_t val) {
    return static_cast<uint64_t>(val) & ((1ull << bitsize) - 1);
}

struct EnumConst {
    struct UVal {
        // TODO: bool
        const enum Kind { Kint, Kchar } kind;
        const size_t bitsize;
        const llvm::APSInt val;
        UVal() = delete;
        UVal(llvm::APSInt v) : kind{Kint}, bitsize{0}, val{v} {}
        UVal(size_t sz, llvm::APSInt v) : kind{Kchar}, bitsize{sz}, val{v} {}

        fmt::Formatter &print(CoqPrinter &print) const {
            switch (kind) {
            case Kint: {
                return print.output() << "(inr " << val << ")";
            }
            case Kchar: {
                auto c = toBRiCkCharacter(bitsize, val.getExtValue());
                return print.output() << "(inl " << c << "%N)";
            }
            default:
                always_assert(false);
            }
        }
    };

    const EnumConstantDecl &ec;
    const EnumDecl &ed;
    const QualType ut;
    const UVal uv;

    EnumConst() = delete;
    EnumConst(const EnumConstantDecl &c, const EnumDecl &e, const QualType u,
              const UVal v)
        : ec{c}, ed{e}, ut{u}, uv{v} {}
};

static const EnumConstantDecl &enumConstToDecl(const EnumConst &c) {
    return c.ec;
}

static std::optional<EnumConst> crackEnumConst(const EnumConstantDecl &decl,
                                               CoqPrinter &print,
                                               ClangPrinter &cprint,
                                               const ASTContext &ctxt) {
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("crackEnumConst", loc::of(decl));
    auto fail = [&](const Twine &msg) NODISCARD -> std::optional<EnumConst> {
        unsupported(cprint, loc::of(decl),
                    Twine("enumeration constant: ").concat(msg));
        return std::nullopt;
    };
    auto ed = dyn_cast_or_null<EnumDecl>(decl.getDeclContext());
    if (!ed)
        return fail("no enum");
    auto ut = ed->getIntegerType();
    if (ut.isNull())
        return fail("underlying type not integral");
    auto bt = ut.getTypePtr()->getAs<BuiltinType>();
    if (!bt) {
        /*
        TODO: With work here and in Coq, we might support constants in
        enumerations with dependent underlying types.
        */
        return fail("underlying integral type not a builtin");
    }
    if (isTemplate(*ed)) {
        /*
        TODO: With work here, we could print concrete enumeration
        constants in dependent scopes.
        */
        return fail("dependent scope");
    }

    auto ret = [&](auto uv) -> std::optional<EnumConst> {
        EnumConst c(decl, *ed, ut, uv);
        return {c};
    };
    auto v = decl.getInitVal();
    if (isBRiCkCharacterType(*bt))
        return ret(EnumConst::UVal(ctxt.getTypeSize(bt), v));
    else
        return ret(EnumConst::UVal(v));
}

static fmt::Formatter &printEnumConst(CoqPrinter &print, const EnumConst &c,
                                      ClangPrinter &cprint,
                                      const ASTContext &) {
    auto &[decl, ed, ut, uv] = c;
    if (ClangPrinter::debug && cprint.trace(Trace::Decl))
        cprint.trace("printEnumConst", loc::of(decl));

    cprint.printName(print, ed) << fmt::nbsp;
    cprint.printQualType(print, ut, loc::of(decl)) << fmt::nbsp;
    uv.print(print) << fmt::nbsp;
    if (auto e = decl.getInitExpr()) {
        guard::some _(print);
        cprint.printExpr(print, e);
    } else
        print.none();
    return print.output();
}
} // namespace

static const DeclPrinter Denum("Denum", "Dtemplated_enum", printEnum,
                               DeclPrinter<EnumDecl>::alwaysValid);
static const DeclPrinter Denum_constant("Denum_constant",
                                        "Dtemplated_enum_constant",
                                        printEnumConst,
                                        DeclPrinter<EnumConst>::alwaysValid);

// Static asserts
namespace {
static const StringLiteral *staticAssertMessage(const StaticAssertDecl &decl) {
#if CLANG_VERSION_MAJOR <= 16
    return decl.getMessage();
#else
    return dyn_cast_or_null<StringLiteral>(decl.getMessage());
#endif
}
} // namespace

class PrintDecl
    : public ConstDeclVisitorArgs<PrintDecl, bool, CoqPrinter &, ClangPrinter &,
                                  const ASTContext &> {
private:
    PrintDecl() = default;

public:
    static PrintDecl printer;

    bool VisitDecl(const Decl *decl, CoqPrinter &print, ClangPrinter &cprint,
                   const ASTContext &) {
        unsupported(cprint, loc::of(decl), "declaration");
        return false;
    }

#define IGNORE(D)                                                              \
    bool Visit##D(const D *, CoqPrinter &, ClangPrinter &,                     \
                  const ASTContext &) {                                        \
        return false;                                                          \
    }

    IGNORE(EmptyDecl)
    IGNORE(FriendDecl)
    IGNORE(IndirectFieldDecl)
    IGNORE(LinkageSpecDecl)
    IGNORE(UsingDecl)
    IGNORE(UsingDirectiveDecl)
    IGNORE(UsingShadowDecl)
    IGNORE(UnresolvedUsingTypenameDecl)

#undef IGNORE

    // Variables

    bool VisitVarDecl(const VarDecl *decl, CoqPrinter &print,
                      ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitVarDecl", loc::of(decl));

        return Dvariable.print(*decl, print, cprint, ctxt);
    }

    // Functions

    bool VisitFunctionDecl(const FunctionDecl *decl, CoqPrinter &print,
                           ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitFunctionDecl", loc::of(decl));
        return Dfunction.print(*decl, print, cprint, ctxt);
    }

    bool VisitCXXMethodDecl(const CXXMethodDecl *decl, CoqPrinter &print,
                            ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitCXXMethodDecl", loc::of(decl));
        return Dmethod.print(*decl, print, cprint, ctxt);
    }

    bool VisitCXXConstructorDecl(const CXXConstructorDecl *decl,
                                 CoqPrinter &print, ClangPrinter &cprint,
                                 const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitCXXConstructorDecl", loc::of(decl));
        return Dconstructor.print(*decl, print, cprint, ctxt);
    }

    bool VisitCXXDestructorDecl(const CXXDestructorDecl *decl,
                                CoqPrinter &print, ClangPrinter &cprint,
                                const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitCXXDestructorDecl", loc::of(decl));
        return Ddestructor.print(*decl, print, cprint, ctxt);
    }

    // Type aliases

    bool VisitTypedefNameDecl(const TypedefNameDecl *decl, CoqPrinter &print,
                              ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitTypedefNameDecl", loc::of(decl));

        if (cprint.printTypedefs()) {
            // TODO: Adjust `type_table_le` and the template logic.
            return Dtypedef.print(*decl, print, cprint, ctxt);
        } else {
            return false;
        }
    }

    // Types

    template <typename D>
    bool printType(const DeclPrinter<D> &printer, const D &decl,
                   CoqPrinter &print, ClangPrinter &cprint,
                   const ASTContext &ctxt) {
        if (decl.isCompleteDefinition())
            return printer.print(decl, print, cprint, ctxt);
        else
            return Dtype.print(decl, print, cprint, ctxt);
    }

    bool VisitUnionDecl(const CXXRecordDecl *decl, CoqPrinter &print,
                        ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitUnionDecl", loc::of(decl));
        return printType(Dunion, *decl, print, cprint, ctxt);
    }

    bool VisitStructDecl(const CXXRecordDecl *decl, CoqPrinter &print,
                         ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitStructDecl", loc::of(decl));
        if (!print.templates() && hasVirtualBases(*decl))
            return printType(Dvstruct, *decl, print, cprint, ctxt);
        return printType(Dstruct, *decl, print, cprint, ctxt);
    }

    bool printImplicitMembers(const CXXRecordDecl &decl, CoqPrinter &print,
                              ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("printImplicitMembers", loc::of(decl));

        if (decl.isDependentContext())
            return false;

        auto findCtor = [&](auto pred) -> const CXXConstructorDecl * {
            for (auto ctor : decl.ctors()) {
                if (ctor && ctor->isImplicit() && pred(*ctor))
                    return ctor;
            }
            return nullptr;
        };

        auto findMethod = [&](auto pred) -> const CXXMethodDecl * {
            for (auto method : decl.methods()) {
                if (method && method->isImplicit() && pred(*method))
                    return method;
            }
            return nullptr;
        };

        const auto *default_ctor = findCtor([](const CXXConstructorDecl &ctor) {
            return ctor.isDefaultConstructor();
        });
        const auto *copy_ctor = findCtor([](const CXXConstructorDecl &ctor) {
            return ctor.isCopyConstructor();
        });
        const auto *move_ctor = findCtor([](const CXXConstructorDecl &ctor) {
            return ctor.isMoveConstructor();
        });
        const auto *copy_assign = findMethod([](const CXXMethodDecl &method) {
            return method.isCopyAssignmentOperator();
        });
        const auto *move_assign = findMethod([](const CXXMethodDecl &method) {
            return method.isMoveAssignmentOperator();
        });
        const auto *dtor = decl.getDestructor();

        /*
        Skip members that would be defined as deleted, which elaboration does
        not emit either. clang records this on the class for the cases that
        need no overload resolution, and declares the member eagerly for the
        others, so the getters below are only called when they are valid.
        The default constructor is the exception: clang decides it only when
        declaring the member, so we only catch reference members.
        */
        bool printed = false;
        // A trivial member has a [Defaulted] body (see <<parser.v>>).  The
        // logic does not support the copy/move operations of some unions
        // (see `printDefaultedUnionCopyOrMove`), so they are never trivial
        // here.
        bool unsupported_union =
            decl.isUnion() && (hasPotentiallyOverlappingField(decl) ||
                               hasFieldWithNestedConst(decl));
        auto trivial = [&](bool is_trivial) {
            print.output() << fmt::nbsp;
            print.boolean(is_trivial);
        };
        auto trivial_copy = [&](bool is_trivial) {
            trivial(is_trivial && !unsupported_union);
        };
        auto nextImplicit = [&] {
            if (printed && print.templates())
                print.cons();
            printed = true;
        };

        if (!default_ctor && decl.needsImplicitDefaultConstructor() &&
            !decl.hasUninitializedReferenceMember()) {
            nextImplicit();
            guard::ctor _{print, "Oimplicit_default_ctor"};
            cprint.printName(print, decl);
        }
        if (!copy_ctor && decl.needsImplicitCopyConstructor() &&
            (!decl.hasUserDeclaredCopyAssignment() ||
             decl.hasTrivialCopyConstructor()) &&
            !decl.defaultedCopyConstructorIsDeleted()) {
            nextImplicit();
            guard::ctor _{print, "Oimplicit_copy_ctor"};
            cprint.printName(print, decl) << fmt::nbsp;
            print.boolean(decl.hasCopyConstructorWithConstParam());
            trivial_copy(decl.hasTrivialCopyConstructor());
        }
        if (!move_ctor && decl.needsImplicitMoveConstructor() &&
            !decl.defaultedMoveConstructorIsDeleted()) {
            nextImplicit();
            guard::ctor _{print, "Oimplicit_move_ctor"};
            cprint.printName(print, decl) << fmt::nbsp;
            print.boolean(false);
            trivial_copy(decl.hasTrivialMoveConstructor());
        }
        if (!copy_assign && decl.needsImplicitCopyAssignment() &&
            !decl.hasUserDeclaredCopyConstructor() &&
            decl.hasSimpleCopyAssignment()) {
            nextImplicit();
            guard::ctor _{print, "Oimplicit_copy_assign"};
            cprint.printName(print, decl) << fmt::nbsp;
            print.boolean(decl.hasCopyAssignmentWithConstParam());
            trivial_copy(decl.hasTrivialCopyAssignment());
        }
        if (!move_assign && decl.needsImplicitMoveAssignment() &&
            decl.hasSimpleMoveAssignment()) {
            nextImplicit();
            guard::ctor _{print, "Oimplicit_move_assign"};
            cprint.printName(print, decl);
            trivial_copy(decl.hasTrivialMoveAssignment());
        }
        if (!dtor && decl.needsImplicitDestructor() &&
            !decl.defaultedDestructorIsDeleted()) {
            nextImplicit();
            guard::ctor _{print, "Oimplicit_dtor"};
            cprint.printName(print, decl);
            trivial(decl.hasTrivialDestructor());
        }
        return printed;
    }

    bool VisitCXXRecordDecl(const CXXRecordDecl *decl, CoqPrinter &print,
                            ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitCXXRecordDecl", loc::of(decl));
        bool printed = false;
        if (decl->isCompleteDefinition() && !print.templates()) {
            printed = printImplicitMembers(*decl, print, cprint, ctxt);
        }
        if (decl->isStruct() or decl->isClass()) {
            return VisitStructDecl(decl, print, cprint, ctxt) || printed;
        } else if (decl->isUnion()) {
            return VisitUnionDecl(decl, print, cprint, ctxt) || printed;
        } else {
            std::string msg;
            llvm::raw_string_ostream os{msg};
            os << "CXXRecord with tag kind " << decl->getKindName();
            unsupported(cprint, loc::of(decl), msg);
            return printed;
        }
    }

    bool VisitRecordDecl(const RecordDecl *decl, CoqPrinter &print,
                         ClangPrinter &cprint, const ASTContext &ctxt) {

        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitRecordDecl", loc::of(decl));

        // the visitor should always visit the subclass first
        always_assert(!isa<CXXRecordDecl>(decl));
        if (decl->isStruct()) {
            return printType(Drecord_struct, *decl, print, cprint, ctxt);
        } else if (decl->isUnion()) {
            return printType(Drecord_union, *decl, print, cprint, ctxt);
        } else {
            std::string msg;
            llvm::raw_string_ostream os{msg};
            os << "Record with tag kind " << decl->getKindName();
            unsupported(cprint, loc::of(decl), msg);
            return false;
        }
    }

    // Declarations that are only indirectly templated

    bool VisitEnumDecl(const EnumDecl *decl, CoqPrinter &print,
                       ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitEnumDecl", loc::of(decl));

        // The isCompleteDefinition in printType seems inadequate for
        // enumerations.
        if (decl->getIntegerType().isNull()) {
            if (!decl->getIdentifier()) {
                unsupported(cprint, loc::of(decl),
                            "anonymous forward declaration");
                return false;
            } else
                return Dtype.print(*decl, print, cprint, ctxt);
        } else
            return Denum.print(*decl, print, cprint, ctxt);
    }

    bool VisitEnumConstantDecl(const EnumConstantDecl *decl, CoqPrinter &print,
                               ClangPrinter &cprint, const ASTContext &ctxt) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitEnumConstantDecl", loc::of(decl));
        if (auto c = crackEnumConst(*decl, print, cprint, ctxt))
            return Denum_constant.print<EnumConstantDecl, enumConstToDecl>(
                *c, print, cprint, ctxt);
        else
            return false;
    }

    bool VisitStaticAssertDecl(const StaticAssertDecl *decl, CoqPrinter &print,
                               ClangPrinter &cprint, const ASTContext &) {
        if (ClangPrinter::debug && cprint.trace(Trace::Decl))
            cprint.trace("VisitStaticAssertDecl", loc::of(decl));
        /*
        TODO: There _might_ be a case for supporting templated static
        asserts (e.g., when they have complicated proofs based mostly on
        templated code)).
        */
        if (auto e = decl->getAssertExpr()) {
            guard::ctor _(print, print.templates() ? "Dtemplated_static_assert"
                                                   : "Dstatic_assert");
            /*
            TODO: We insist on a StringLiteral message (the historical
            type). Consider dropping that requirement and using
            Stmt::printPretty.
            */
            if (auto msg = staticAssertMessage(*decl)) {
                guard::some _(print);
                print.str(msg->getString());
            } else {
                print.none();
            }
            print.output() << fmt::nbsp;
            cprint.printExpr(print, e);
            return true;
        } else {
            unsupported(cprint, loc::of(decl),
                        "static assert without expression");
            return false;
        }
    }
};

PrintDecl PrintDecl::printer;

bool ClangPrinter::printDecl(CoqPrinter &print, const clang::Decl *decl) {
    if (trace(Trace::Decl))
        trace("printDecl", loc::of(decl));
    return PrintDecl::printer.Visit(decl, print, *this, *context_);
}
