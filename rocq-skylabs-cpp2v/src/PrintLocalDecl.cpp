/*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "AsmAnalysis.hpp"
#include "ClangPrinter.hpp"
#include "CoqPrinter.hpp"
#include "DeclVisitorWithArgs.h"
#include "Formatter.hpp"
#include "Logging.hpp"
#include "OpaqueNames.hpp"
#include "clang/Frontend/CompilerInstance.h"

using namespace clang;

class PrintLocalDecl : public ConstDeclVisitorArgs<PrintLocalDecl, bool> {
public:
    PrintLocalDecl(CoqPrinter &print, ClangPrinter &cprint, OpaqueNames &names,
                   bool vla_bounds_printed)
        : print(print), cprint(cprint), names(names),
          vla_bounds_printed(vla_bounds_printed) {}

private:
    CoqPrinter &print;
    ClangPrinter &cprint;
    OpaqueNames &names;
    bool vla_bounds_printed;

    CXXDestructorDecl *get_dtor(QualType qt) {
        if (auto rd = qt->getAsCXXRecordDecl()) {
            return rd->getDestructor();
        } else if (auto ary = qt->getAsArrayTypeUnsafe()) {
            return get_dtor(ary->getElementType());
        } else {
            return nullptr;
        }
    }

    void printDestructor(QualType qt) {
        // TODO when destructors move to classes, we can change this
        if (auto dest = get_dtor(qt)) {
            print.some();
            cprint.printName(print, *dest);
            print.end_ctor();
        } else {
            print.none();
        }
    }

    // Clang evaluates the array bounds of a variably modified type where a
    // variable of that type is declared, and [Dvar] and [Dinit] have no
    // place for them. A declaration statement prints them as a
    // [Dvla_bounds] before the variable ([bounds_printed]). This is the
    // backstop for a variable whose bounds nothing printed: the holding
    // variable of a structured binding, and a condition variable, although
    // [PrintStmt] prints the statement of such a condition as unsupported.
    fmt::Formatter &printVarType(const VarDecl &decl, bool bounds_printed) {
        if (bounds_printed || ClangPrinter::varVlaBounds(decl).empty())
            return cprint.printVarType(print, decl);
        guard::ctor _(print, "Tunsupported", false);
        return print.str("variable of a variably modified type");
    }

public:
    bool Visit(const Decl *decl) {
        if (decl->isInvalidDecl()) {
            print.output() << "Derror";
            return true;
        } else
            return ConstDeclVisitorArgs<PrintLocalDecl, bool>::Visit(decl);
    }

    bool VisitVarDecl(const VarDecl *decl) {
        auto reg = asm_analysis::registerOf(*decl);
        // TODO: The following seems to be unsupported by parser.v
        if (decl->hasExternalStorage()) {
            return false;

        } else if (decl->isStaticLocal()) {
            bool thread_safe =
                cprint.getCompiler().getLangOpts().ThreadsafeStatics;
            print.ctor("Dinit");
            print.output() << fmt::BOOL(thread_safe) << fmt::nbsp;
            cprint.printName(print, *decl);
            print.output() << fmt::nbsp;
        } else {
            print.ctor(reg.empty() ? "Dvar" : "Dregister");
            print.str(decl->getNameAsString()) << fmt::nbsp;
        }

        printVarType(*decl, vla_bounds_printed);
        print.output() << fmt::nbsp;

        if (!reg.empty())
            print.str(reg) << fmt::nbsp;

        if (auto init = decl->getInit()) {
            print.some();
            ClangPrinter::InitializedVar var(cprint, *decl, init);
            cprint.printInitAt(print, init, decl->getType(), names);
            print.end_ctor();
        } else {
            print.none();
        }

        print.end_ctor();
        return true;
    }

    bool VisitTypeDecl(const TypeDecl *decl) {
        using namespace logging;
        debug() << "local type declarations are (currently) not well supported "
                << decl->getDeclKindName() << " (at "
                << cprint.sourceRange(decl->getSourceRange()) << ")\n";
        return false;
    }

    bool VisitStaticAssertDecl(const StaticAssertDecl *decl) { return false; }

    bool VisitDecl(const Decl *decl) {
        using namespace logging;
        debug() << "unexpected local declaration while printing local decl "
                << decl->getDeclKindName() << " (at "
                << cprint.sourceRange(decl->getSourceRange()) << ")\n";
        return false;
    }

    bool VisitDecompositionDecl(const DecompositionDecl *decl) {
        print.ctor("Ddecompose");

        // [Ddecompose] makes a new object each time control passes through
        // the declaration, and destroys it at the end of the block. With
        // <<static>>, there is one hidden variable (an object or a
        // reference), and with <<thread_local>> one for each thread
        // (<https://eel.is/c++draft/dcl.struct.bind#1>). It is initialized
        // once: a constant initialization occurs before control reaches the
        // declaration (<https://eel.is/c++draft/basic.start.static#2>), and
        // a dynamic one the first time control passes through it
        // (<https://eel.is/c++draft/stmt.dcl#3>). BRiCk has no form for
        // such a declaration, so its initializer is unsupported and no rule
        // runs it. The uses of its bindings are unsupported too (see
        // [VisitDeclRefExpr]).
        //
        // [Ddecompose] also gives the object the alignment of its type, and
        // the compilers can give it less, for example with
        // <<__attribute__((aligned(1))) auto [x, y] = e;>>.
        if (decl->hasLocalStorage() && !cprint.underAlignedBinding(*decl)) {
            ClangPrinter::InitializedVar var(cprint, *decl, decl->getInit());
            cprint.printExpr(print, decl->getInit(), names);
        } else {
            cprint.printUnsupportedBindingInit(print, *decl);
        }

        int index = names.push_anon(decl);
        print.output() << fmt::nbsp << "(localname.anon " << index << ")";

        print.output() << fmt::nbsp;

        print.list(decl->bindings(), [&](const BindingDecl *b) -> void {
            if (auto *var = b->getHoldingVar()) {
                guard::ctor _{print, "Bvar"};
                print.str(var->getName()) << fmt::nbsp;
                printVarType(*var, false) << fmt::nbsp;

                auto init = var->getInit();
                always_assert(init &&
                              "binding variables must have initializers");
                ClangPrinter::InitializedVar holding(cprint, *var, init);
                cprint.printExprAt(print, init, var->getType(), names);
            } else {
                // If there is no holding variable, then there is no allocation
                // here.
                guard::ctor _{print, "Bbind"};
                print.str(b->getName()) << fmt::nbsp;
                cprint.printQualType(print, b->getType(), loc::of(b))
                    << fmt::nbsp;
                cprint.printExpr(print, b->getBinding(), names);
            }
        });

        names.pop_anon(decl);

        print.end_ctor();
        return true;
    }
};

fmt::Formatter &
ClangPrinter::printUnsupportedBindingInit(CoqPrinter &print,
                                          const VarDecl &decl) {
    const char *why = decl.hasLocalStorage()
                          ? "under-aligned structured binding declaration"
                          : "structured binding declaration with static or "
                            "thread storage duration";
    error_prefix(logging::unsupported(), loc::of(decl))
        << "warning: unsupported " << why << "\n";
    guard::ctor _(print, "Eunsupported", false);
    print.str(why) << fmt::nbsp;
    return printQualType(print, decl.getType(), loc::of(decl));
}

bool ClangPrinter::printLocalDecl(CoqPrinter &print, const clang::Decl *decl,
                                  bool vla_bounds_printed) {
    if (trace(Trace::Local))
        trace("printLocalDecl", loc::of(decl));
    OpaqueNames names;
    return PrintLocalDecl{print, *this, names, vla_bounds_printed}.Visit(decl);
}
