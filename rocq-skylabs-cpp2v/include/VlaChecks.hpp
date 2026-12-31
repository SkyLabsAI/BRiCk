/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#pragma once
#include <clang/Basic/SourceLocation.h>

namespace clang {
class ASTContext;
class Token;
} // namespace clang

// In C++, GCC evaluates the bounds of variable-length arrays that C++ and
// Clang do not evaluate, if the bounds have a side effect. cpp2v prints a check
// for the bounds in the source of each function (see
// [ClangPrinter::printVlaCheck]). The two checks here refuse the translation
// units where a check in the AST is not possible or not sufficient. See also
// [syntax/vla.v].

/// Finds an array bound in the arguments of an attribute. GCC evaluates these
/// arguments also if it ignores the attribute, but the AST does not have the
/// arguments of all attributes: Clang drops the attributes that it ignores, and
/// keeps only the value of an argument such as that of `vector_size`. Thus this
/// class looks at the tokens, after macro expansion.
///
/// It accepts a bound that is empty or one decimal literal, such as the bound
/// of `sizeof(int[4])`. It also finds array subscripts and lambda captures,
/// because the tokens do not show the difference. The specifier `alignas` is
/// not an attribute here: the AST has its argument.
class AttributeBoundFinder {
public:
    /// Look at the next token of the translation unit.
    void visit(const clang::Token &);

    /// The first token of the first bound, or an invalid location.
    clang::SourceLocation found() const { return found_; }

private:
    enum class State {
        /// Not in an attribute.
        Outside,
        /// Not in an attribute, after `[`.
        AfterSquare,
        /// In an attribute.
        Attribute,
        /// In an attribute, after `[` and possibly decimal literals.
        Bound,
    } state_{State::Outside};
    /// The number of the open brackets of the attribute, of all kinds.
    unsigned depth_{0};
    clang::SourceLocation found_;
};

/// Refuse a translation unit with a `constexpr` function if a bound with a side
/// effect is in its source. The value of a constant that comes from this
/// function can be different in GCC and Clang, and the AST has only the value
/// of Clang. This includes the bounds that the declaration of a variable
/// evaluates, because Clang does not evaluate them in a constant expression.
void checkConstexprVlaBounds(clang::ASTContext &);
