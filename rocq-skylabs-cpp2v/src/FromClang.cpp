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
#include "ClangPrinter.hpp"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/Version.inc"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/StmtCXX.h"
#include "clang/Sema/EnterExpressionEvaluationContext.h"
#include "clang/Sema/Initialization.h"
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

    // A trivial copy constructor is necessary although it is deprecated: the
    // implementation can use it to pass or return the class by value
    // ([class.temporary]/3; see [printPassByTemporary] in <<PrintDecl.cpp>>).
    if (decl->needsImplicitCopyConstructor() and
        (not decl->hasUserDeclaredCopyAssignment() or
         decl->hasTrivialCopyConstructor()))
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

namespace {
struct CollectHandlerVariables : RecursiveASTVisitor<CollectHandlerVariables> {
    std::vector<VarDecl *> variables;
    bool shouldVisitTemplateInstantiations() const { return true; }
    bool shouldVisitImplicitCode() const { return true; }
    bool VisitCXXCatchStmt(CXXCatchStmt *handler) {
        if (auto var = handler->getExceptionDecl())
            variables.push_back(var);
        return true;
    }
};

// The results of [BuildHandlerVariableInits], by variable. cpp2v keeps them
// here and does not change the variables in Clang's AST. The table is for
// the translation unit that [toCoqModule] prints;
// [BuildHandlerVariableInits] clears it.
llvm::DenseMap<const VarDecl *, const Expr *> handler_variable_inits;
} // namespace

// The variable of a handler is copy-initialized from the exception object
// (https://eel.is/c++draft/except.handle#15). For a variable of class type,
// Clang builds this initialization, a constructor call on an opaque value
// that stands for the exception object, and then keeps it only if the
// constructor is not trivial (Sema::BuildExceptionDeclaration). So Clang's
// AST does not name the constructor of a trivial copy.
//
// This builds the same initialization again, in the context of the function
// of the handler, for each variable of class type without an initializer.
// The constructor is trivial, and Clang already used it for the first
// initialization, so this declares and defines nothing new. It suppresses
// all diagnostics. If the initialization fails, there is no result.
void BuildHandlerVariableInits(TranslationUnitDecl *tu, Sema &sema) {
    handler_variable_inits.clear();
    CollectHandlerVariables collect;
    collect.TraverseDecl(tu);
    auto &ctxt = sema.getASTContext();
    auto &diags = sema.getDiagnostics();
    for (auto var : collect.variables) {
        auto type = var->getType();
        if (var->getInit() || var->isInvalidDecl() || type->isDependentType() ||
            !type->getAsCXXRecordDecl())
            continue;
        auto loc = var->getLocation();
        bool suppressed = diags.getSuppressAllDiagnostics();
        diags.setSuppressAllDiagnostics(true);
        {
            Sema::ContextRAII context(sema, var->getDeclContext());
            EnterExpressionEvaluationContext scope(
                sema, Sema::ExpressionEvaluationContext::PotentiallyEvaluated);
            auto entity = InitializedEntity::InitializeVariable(var);
            auto kind = InitializationKind::CreateCopy(loc, SourceLocation());
            Expr *object = new (ctxt) OpaqueValueExpr(
                loc, ctxt.getExceptionObjectType(type), VK_LValue, OK_Ordinary);
            InitializationSequence sequence(sema, entity, kind, object);
            auto result = sequence.Perform(sema, entity, kind, object);
            if (!result.isInvalid())
                if (auto init = dyn_cast_or_null<CXXConstructExpr>(result.get()))
                    handler_variable_inits[var] = init;
        }
        diags.setSuppressAllDiagnostics(suppressed);
    }
}

const Expr *HandlerVariableInit(const VarDecl &var) {
    if (auto init = var.getInit())
        return init;
    auto it = handler_variable_inits.find(&var);
    return it == handler_variable_inits.end() ? nullptr : it->second;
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

const CXXMethodDecl *LambdaInvokerCallOperator(const CXXMethodDecl &invoker) {
    const CXXRecordDecl *lambda = invoker.getParent();
    const CXXMethodDecl *callop = lambda->getLambdaCallOperator();
    if (!callop || !lambda->isGenericLambda())
        return callop;
    auto args = invoker.getTemplateSpecializationArgs();
    auto templ = callop->getDescribedFunctionTemplate();
    if (!args || !templ)
        return nullptr;
    void *pos = nullptr;
    return dyn_cast_or_null<CXXMethodDecl>(
        templ->findSpecialization(args->asArray(), pos));
}

/// Whether the forwarding body of a static invoker can pass on (or return) a
/// value of type [ty] with the existing AST: a reference, which the call
/// binds again, or a scalar, which the call reads. A parameter of class type
/// is not copied by the invoker, and BRiCk has no expression for that.
/// A type that mentions a realigned typedef needs the conversions of
/// [ClangPrinter::printExprAt]; it is not supported here. An rvalue reference
/// to a function is not supported: <<static_cast<F&&>(f)>> is an lvalue
/// (<https://eel.is/c++draft/expr.static.cast#1>), and the type checker of
/// BRiCk does not have this case.
static bool forwardableType(const ASTContext &ctxt, QualType ty) {
    if (ty.isNull() or ty->isDependentType() or ty->isUndeducedType() or
        ty->isVariablyModifiedType() or
        realignedDiffer(ctxt, ty, ty.getCanonicalType(), false))
        return false;
    if (ty->isReferenceType())
        return ty->isLValueReferenceType() or
               not ty->getPointeeType()->isFunctionType();
    return not ty.isVolatileQualified() and
           (ty->isIntegralOrEnumerationType() or ty->isRealFloatingType() or
            ty->isPointerType() or ty->isMemberPointerType() or
            ty->isNullPtrType());
}

const char *UnforwardableLambdaInvoker(const CXXMethodDecl &decl) {
    auto &ctxt = decl.getASTContext();
    auto callop = LambdaInvokerCallOperator(decl);
    if (decl.isDependentContext())
        return "in a template";
    if (not callop or callop->isStatic() or callop->isDependentContext() or
        callop->param_size() != decl.param_size())
        return "no matching function call operator";
    if (decl.isVariadic())
        return "variadic";
    auto ret = decl.getReturnType();
    if (not ret->isVoidType() and not forwardableType(ctxt, ret))
        return "return type is not supported";
    for (auto param : decl.parameters())
        if (not forwardableType(ctxt, param->getType()))
            return "parameter type is not supported";
    return nullptr;
}
