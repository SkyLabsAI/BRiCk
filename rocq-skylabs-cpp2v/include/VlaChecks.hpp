/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#pragma once

namespace clang {
class ASTContext;
}

/// Refuse a translation unit if the compilers do not agree on the evaluation of the
/// bound of a variable-length array (SkyLabsAI/BRiCk#793).
///
/// Clang and GCC evaluate the bounds in the type of a variable or of a parameter,
/// and in a `typedef`. GCC can also evaluate the bounds of all other
/// variable-length arrays. Clang evaluates some of them (in an explicit cast), but
/// not the others. For example, this function returns 1 with Clang and 2 with GCC:
///
///   int f() { int n = 1; unsigned long k = sizeof(sizeof(int[n++])); return n; }
///
/// This depends on the bound. GCC evaluates it not only if it has a side effect:
/// also, for example, if it creates an object, or reads a `thread_local` variable.
/// So this function accepts only the name of a local variable there.
///
/// Such a bound can be in each place where C++ permits a type or an expression:
/// in `decltype`, in an argument of a template or of an attribute, in a default
/// argument, and so on. Clang does not keep all of them in the declarations and
/// statements. But the context has each type that Clang has made, so this function
/// looks at the variable-length arrays there.
///
/// It also refuses bounds in declarations if Clang does not evaluate them one time:
/// - in a `constexpr` function and in a statement expression, for which Clang can
///   compute a constant;
/// - in the types of the parameters of a virtual function: Clang evaluates them
///   two times if the call goes through a thunk;
/// - in the types of the parameters of a naked function: Clang does not evaluate
///   them.
void checkVlaBounds(clang::ASTContext &);
