/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "VlaChecks.hpp"
#include "ClangPrinter.hpp"
#include "Location.hpp"
#include "Logging.hpp"
#include <clang/AST/ASTContext.h>
#include <clang/AST/Decl.h>
#include <clang/AST/DeclCXX.h>
#include <clang/AST/Expr.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Lex/Token.h>
#include <vector>

using namespace clang;

// A literal such as `4` or `4ul`. This does not hold for a literal with a
// user-defined suffix, which is a call.
static bool isDecimalLiteral(const Token &token) {
    return token.is(tok::numeric_constant) && token.getLiteralData() &&
           StringRef(token.getLiteralData(), token.getLength())
                   .find_first_not_of("0123456789'uUlLzZ") == StringRef::npos;
}

void AttributeBoundFinder::visit(const Token &token) {
    if (state_ == State::Outside || state_ == State::AfterSquare) {
        // In C++, two `[` tokens always start an attribute.
        if (token.is(tok::l_square) && state_ == State::AfterSquare) {
            state_ = State::Attribute;
            depth_ = 2;
        } else if (token.is(tok::l_square))
            state_ = State::AfterSquare;
        else if (token.is(tok::kw___attribute))
            state_ = State::Attribute;
        else
            state_ = State::Outside;
        return;
    }
    if (state_ == State::Bound && token.isNot(tok::r_square) &&
        !isDecimalLiteral(token)) {
        if (found_.isInvalid())
            found_ = token.getLocation();
        state_ = State::Attribute;
    }
    switch (token.getKind()) {
    case tok::l_square:
        state_ = State::Bound;
        ++depth_;
        break;
    case tok::l_paren:
    case tok::l_brace:
        ++depth_;
        break;
    case tok::r_square:
    case tok::r_paren:
    case tok::r_brace:
        state_ = --depth_ == 0 ? State::Outside : State::Attribute;
        break;
    default:
        break;
    }
}

namespace {
struct ConstexprBoundFinder : RecursiveASTVisitor<ConstexprBoundFinder> {
    ASTContext &context;
    explicit ConstexprBoundFinder(ASTContext &context) : context{context} {}

    // Clang evaluates the specializations of templates, not their patterns.
    bool shouldVisitTemplateInstantiations() const { return true; }
    // The call operators of lambdas.
    bool shouldVisitImplicitCode() const { return true; }

    bool VisitFunctionDecl(FunctionDecl *decl) {
        // This holds also for a function that is implicitly `constexpr`, such
        // as the call operator of a lambda, if Clang can evaluate it.
        if (!decl->isConstexpr() || decl->isDependentContext() ||
            !decl->doesThisDeclarationHaveABody())
            return true;
        for (auto bound : ClangPrinter::sourceVlaBounds(
                 *decl, decl->getBody(), /*declared=*/true))
            if (bound->HasSideEffects(context)) {
                logging::fatal()
                    << loc::prefix(loc::of(bound), context, decl)
                    << "error: cpp2v does not support an array bound with a "
                       "side effect in a constexpr function: GCC and Clang can "
                       "compute different constants (SkyLabsAI/BRiCk#793)\n";
                logging::die();
            }
        return true;
    }
};
} // namespace

void checkConstexprVlaBounds(ASTContext &context) {
    // Most translation units have no variable-length array.
    if (llvm::none_of(context.getTypes(), [](const Type *type) {
            return isa<VariableArrayType>(type);
        }))
        return;
    ConstexprBoundFinder finder{context};
    finder.TraverseAST(context);
    // The declarations do not contain each lambda that Clang evaluates. For
    // example, Clang creates a new lambda when it checks if a type satisfies a
    // concept. But the context has the types of all classes.
    std::vector<CXXRecordDecl *> classes;
    for (auto type : context.getTypes())
        if (auto record = dyn_cast<RecordType>(type))
            if (auto decl = dyn_cast<CXXRecordDecl>(record->getDecl()))
                classes.push_back(decl);
    for (auto decl : classes)
        if (auto definition = decl->getDefinition())
            finder.TraverseDecl(definition);
}
