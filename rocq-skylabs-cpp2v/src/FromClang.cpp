/*
 * Copyright (c) 2020-2021 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 *
 * This work is derived from code in the LLVM Project licensed under Apache
 * License v2.0 with LLVM Exceptions. See https://llvm.org/LICENSE.txt for
 * license information. SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
 */
#include "FromClang.hpp"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/Version.inc"
#include "clang/Sema/Sema.h"
#include "llvm/ADT/DenseMap.h"
#include <optional>
#include <vector>

using namespace clang;

// The following code is based on [ForceDeclarationOfImplicitMembers]
// except that it does not generate deprecated members.
// See
// https://github.com/llvm/llvm-project/blob/ed4afd1bba8347e1d7ea943c242fccabf606489c/clang/lib/Sema/SemaLookup.cpp#L992
void GenerateUndeprecatedImplicitMembers(CXXRecordDecl *decl, Sema &sema) {
    if (decl->needsImplicitDefaultConstructor())
        sema.DeclareImplicitDefaultConstructor(decl);

    if (decl->needsImplicitCopyConstructor() and
        not decl->hasUserDeclaredCopyAssignment())
        sema.DeclareImplicitCopyConstructor(decl);

    if (decl->needsImplicitCopyAssignment() and
        not decl->hasUserDeclaredCopyConstructor())
        sema.DeclareImplicitCopyAssignment(decl);

    if (sema.getLangOpts().CPlusPlus11) {
        // NOTE: It seems like these should have similar checks to
        // the copy versions, but apparently they are not deprecated.
        if (decl->needsImplicitMoveConstructor())
            sema.DeclareImplicitMoveConstructor(decl);

        if (decl->needsImplicitMoveAssignment())
            sema.DeclareImplicitMoveAssignment(decl);
    }

    if (decl->needsImplicitDestructor())
        sema.DeclareImplicitDestructor(decl);
}

namespace {
struct CollectRecords : RecursiveASTVisitor<CollectRecords> {
    std::vector<CXXRecordDecl *> records;
    bool shouldVisitTemplateInstantiations() const { return true; }
    bool shouldVisitImplicitCode() const { return true; }
    bool VisitCXXRecordDecl(CXXRecordDecl *decl) {
        records.push_back(decl);
        return true;
    }
};

// The results of [FindVirtualDestructorDeallocation], by destructor:
// [nullptr] if the lookup failed. cpp2v keeps them here and does not change
// the destructors in Clang's AST. The table is for the translation unit that
// [toCoqModule] prints; [FindVirtualDestructorDeallocation] clears it.
llvm::DenseMap<const CXXDestructorDecl *, const FunctionDecl *>
    virtual_dtor_delete;
} // namespace

// The deallocation function of a virtual destructor is selected at the
// definition of the destructor, as for <<delete this>> in a non-virtual
// destructor of the class (https://eel.is/c++draft/class.dtor#15). That lookup
// uses only the scope of the class and the global scope, where the usual
// deallocation functions are declared implicitly in each translation unit
// (https://eel.is/c++draft/basic.stc.dynamic.general#2). Both are complete
// at the end of the class definition, so the declaration of the destructor is
// sufficient.
//
// Clang does the lookup only in a translation unit that defines the
// destructor (Sema::CheckDestructor). Without this function, [s_delete] would
// be [None] in each other translation unit that includes the class, and two
// translation units would disagree about the same class.
//
// This does the same lookup, in the context of the destructor (as
// Sema::CheckDestructor does), so that a private or protected
// <<operator delete>> is accessible. It suppresses all diagnostics. If the
// lookup fails, there is no result. A destructor that already has a
// deallocation function, or that is deleted, is skipped.
//
// The lookup can declare the implicit global allocation functions in the
// translation unit (as a <<new>> or <<delete>> expression does), so they can
// then be printed.
//
// Limits. This lookup sees each declaration of the translation unit, and
// Clang's lookup sees only the declarations before the definition of the
// destructor. So two translation units can still select different functions:
// - when they have different flags (for example -fsized-deallocation);
// - when a type-aware <<operator delete>> (Clang's implementation of P2719,
//   an extension in each language mode) is declared after the definition of
//   the destructor. Then the program calls the function selected without it.
//   Thus, when this lookup selects a type-aware function, cpp2v does not print
//   the class: see [IsLateTypeAwareDeallocation].
// (A sized global <<operator delete>> declared after the definition does not
// change the result: Clang selects the sized form only under
// -fsized-deallocation.)
void FindVirtualDestructorDeallocation(TranslationUnitDecl *tu, Sema &sema) {
    virtual_dtor_delete.clear();
    // Collect first: the lookup can add declarations to the translation unit.
    CollectRecords collect;
    collect.TraverseDecl(tu);
    auto &diags = sema.getDiagnostics();
    for (auto decl : collect.records) {
        if (!NeedsDestructorDeallocationLookup(*decl))
            continue;
        auto dtor = decl->getDestructor();
        auto loc = dtor->isImplicit() ? decl->getLocation() : dtor->getLocation();
        bool suppressed = diags.getSuppressAllDiagnostics();
        diags.setSuppressAllDiagnostics(true);
        FunctionDecl *del = nullptr;
        {
            Sema::ContextRAII context(sema, dtor);
#if 22 <= CLANG_VERSION_MAJOR
            auto name = sema.getASTContext().DeclarationNames.getCXXOperatorName(
                OO_Delete);
            del = sema.FindDeallocationFunctionForDestructor(
                loc, decl, /*Diagnose=*/false, /*LookForGlobal=*/false, name);
#elif 21 <= CLANG_VERSION_MAJOR
            del = sema.FindDeallocationFunctionForDestructor(loc, decl,
                                                             /*Diagnose=*/false);
#else
            del = sema.FindDeallocationFunctionForDestructor(loc, decl);
#endif
        }
        diags.setSuppressAllDiagnostics(suppressed);
        virtual_dtor_delete[dtor] = del;
    }
}

bool NeedsDestructorDeallocationLookup(const CXXRecordDecl &decl) {
    if (!decl.isCompleteDefinition() || decl.isDependentContext() ||
        decl.isInvalidDecl())
        return false;
    auto dtor = decl.getDestructor();
    return dtor && dtor->isVirtual() && !dtor->isDeleted() &&
           !dtor->getOperatorDelete();
}

bool IsLateTypeAwareDeallocation(const CXXDestructorDecl &dtor) {
#if 21 <= CLANG_VERSION_MAJOR
    if (dtor.getOperatorDelete())
        return false;
    auto it = virtual_dtor_delete.find(&dtor);
    return it != virtual_dtor_delete.end() && it->second &&
           it->second->isTypeAwareOperatorNewOrDelete();
#else
    // Clang before 21 has no type-aware allocation functions.
    return false;
#endif
}

std::optional<const FunctionDecl *>
VirtualDestructorDeallocation(const CXXDestructorDecl &dtor) {
    if (auto del = dtor.getOperatorDelete())
        return del;
    auto it = virtual_dtor_delete.find(&dtor);
    if (it == virtual_dtor_delete.end())
        return std::nullopt;
    return it->second;
}
