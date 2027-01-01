/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#pragma once
#include <llvm/ADT/StringRef.h>

namespace clang {
class Expr;
class VarDecl;
} // namespace clang

/// What the meaning of the assembly blocks of a program depends on, but is not
/// in the blocks.
namespace asm_analysis {

/// The register in the declaration of the register variable [decl], for example
/// `register long x asm("r10")`. Empty for all other variables. This is the
/// name in the source. Clang can normalize it, but this would change its meaning
/// for GCC: for x86-64, the register `"38"` is `r8` in Clang and `r10` in GCC.
llvm::StringRef registerOf(const clang::VarDecl &decl);

/// The register of the operand [expr] of an assembly block, if the operand is
/// a register variable and GCC puts it in its register. Empty if not. The
/// operand must be the variable itself. GCC can use another register for
/// `(unsigned long)x`, for a `const` variable, for a variable that a lambda
/// captures (the operand is a member of the closure), and for a reference (the
/// operand is the object, and only its address is in the register). See
/// <https://gcc.gnu.org/onlinedocs/gcc/Local-Register-Variables.html>.
llvm::StringRef operandRegister(const clang::Expr *expr);

} // namespace asm_analysis
