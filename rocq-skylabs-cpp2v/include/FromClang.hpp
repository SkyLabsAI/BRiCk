/*
 * Copyright (c) 2023 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#pragma once
#include "clang/Basic/Builtins.h"
#include "clang/Sema/Sema.h"
#include <optional>

void GenerateUndeprecatedImplicitMembers(clang::CXXRecordDecl *decl,
                                         clang::Sema &sema);

// For each class with a virtual destructor that is only declared in the
// translation unit, find the deallocation function of the destructor.
// See the definition for the details.
void FindVirtualDestructorDeallocation(clang::TranslationUnitDecl *tu,
                                       clang::Sema &sema);

// Whether the deallocation function of [dtor] comes from
// [FindVirtualDestructorDeallocation] and is a type-aware <<operator delete>>.
// Such a function can be declared after the definition of the destructor,
// where Clang's own lookup does not see it, so the result can be wrong.
bool IsLateTypeAwareDeallocation(const clang::CXXDestructorDecl &dtor);

// Whether [FindVirtualDestructorDeallocation] looks up the deallocation
// function of the destructor of [decl]: a complete, non-dependent class with a
// virtual destructor that is not deleted and has no deallocation function in
// Clang's AST.
bool NeedsDestructorDeallocationLookup(const clang::CXXRecordDecl &decl);

// The deallocation function of [dtor]: the one Clang set, or else the result
// of [FindVirtualDestructorDeallocation] ([nullptr] if its lookup failed), or
// else [std::nullopt] if neither has a result.
std::optional<const clang::FunctionDecl *>
VirtualDestructorDeallocation(const clang::CXXDestructorDecl &dtor);

// For each handler whose variable has a class type and no initializer in
// Clang's AST, build the initializer of the variable.
// See the definition for the details.
void BuildHandlerVariableInits(clang::TranslationUnitDecl *tu,
                               clang::Sema &sema);

// The initializer of the variable [var] of a handler: the one in Clang's AST,
// or else the result of [BuildHandlerVariableInits], or else [nullptr].
const clang::Expr *HandlerVariableInit(const clang::VarDecl &var);

// The call operator that the static invoker [invoker] of a lambda calls
// (see [CXXMethodDecl::isLambdaStaticInvoker]): that of its closure type,
// and for a generic lambda the specialization of the call operator template
// with the template arguments of the invoker, as in Clang's
// [CodeGenFunction::EmitLambdaStaticInvokeBody]. [nullptr] if there is none.
const clang::CXXMethodDecl *
LambdaInvokerCallOperator(const clang::CXXMethodDecl &invoker);

// Why cpp2v cannot print the body of the static invoker [invoker] of a lambda
// as a call of its call operator, or [nullptr] if it can.
const char *UnforwardableLambdaInvoker(const clang::CXXMethodDecl &invoker);
