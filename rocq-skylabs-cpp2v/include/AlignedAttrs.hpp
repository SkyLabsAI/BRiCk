/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#pragma once

namespace clang {
class ASTContext;
class Preprocessor;
}

// An <<aligned>> attribute on a typedef is an extension. GCC and Clang do not
// agree on its effect in many uses, and both ignore it in some of them. cpp2v
// takes the alignments, the class layouts and the values of constant expressions
// from Clang. So a use on which the compilers disagree can give a false
// specification a proof, also through a constant such as <<sizeof>>.
//
// cpp2v supports the uses that occur in practice, and stops with an error at each
// other one. With <<typedef int I1 __attribute__((aligned(1)));>>, these are:
// 1. A pointer to a typedef that lowers the alignment of a scalar type, for loads
//    and stores: <<*(const I1 *)p>>.
// 2. A member of such a type: <<struct S { char c; I1 m; I1 a[2]; };>>.
// 3. A typedef that repeats the natural alignment.
//
// A function that the translation unit only declares, without a definition or a use,
// has no effect on the program, so its type can have any typedef. System headers have
// such functions.
//
// A use can be implicit: <<for (int x : s.a)>> and <<[&]() { return s->a[0]; }>>
// deduce <<I1>> for a variable or a result, so they are errors.
//
// Attributes on a class, a variable or a member are supported too, except on a
// bit-field, two different alignments for one class, and <<alignof>> of an
// expression that names a variable or a member with an alignment attribute. A
// typedef of a vector can have each alignment as the type of an object or a
// pointee: cpp2v supports no object of a vector type, and system headers use such
// typedefs.

// Records the <<aligned>> attributes in the tokens that [pp] will produce. Clang
// ignores some of them without a warning, so they are not in the AST. A precompiled
// header or a module has no tokens, so cpp2v stops if the translation unit uses one.
void recordAlignedAttrs(clang::Preprocessor &pp);

// Stops cpp2v if the translation unit has another use of an <<aligned>>
// attribute.
void checkAlignedAttrs(clang::ASTContext &ctxt);
