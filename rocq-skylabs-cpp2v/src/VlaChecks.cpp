/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "VlaChecks.hpp"
#include "Location.hpp"
#include "Logging.hpp"
#include <clang/AST/ASTContext.h>
#include <clang/AST/Attr.h>
#include <clang/AST/Decl.h>
#include <clang/AST/Expr.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Basic/Version.inc>
#include <llvm/ADT/DenseSet.h>
#include <llvm/Support/SaveAndRestore.h>
#include <vector>

using namespace clang;

namespace {

// The bounds in the types of variables and parameters, and in `typedef`s.
struct DeclaredBounds : RecursiveASTVisitor<DeclaredBounds> {
    // Clang and GCC evaluate these bounds one time, where the declaration is.
    llvm::DenseSet<const Expr *> declared;
    // This can be different for these bounds. A function can share a bound with the
    // template that it comes from, so a bound can be in both sets.
    llvm::DenseSet<const Expr *> refused;
    // Clang does not evaluate the bounds if it computes a constant. It can do this
    // for a `constexpr` function and for a statement expression.
    bool in_constant{false};
    llvm::DenseSet<const VarDecl *> loop_variables;

    bool shouldVisitTemplateInstantiations() const { return true; }
    bool shouldVisitImplicitCode() const { return true; }

    // Clang goes from the outermost type inward. The bounds of another typedef
    // were evaluated at its declaration.
    void add(QualType type, bool refuse) {
        while (!type.isNull()) {
            auto ty = type.getTypePtr();
            if (auto array = dyn_cast<ArrayType>(ty)) {
                if (auto vla = dyn_cast<VariableArrayType>(array))
                    (refuse ? refused : declared)
                        .insert(vla->getSizeExpr());
                type = array->getElementType();
            } else if (auto pointer = dyn_cast<PointerType>(ty))
                type = pointer->getPointeeType();
            else if (auto reference = dyn_cast<ReferenceType>(ty))
                type = reference->getPointeeType();
            else if (auto paren = dyn_cast<ParenType>(ty))
                type = paren->getInnerType();
#if CLANG_VERSION_MAJOR < 22
            else if (auto elaborated = dyn_cast<ElaboratedType>(ty))
                type = elaborated->getNamedType();
#endif
            else
                return;
        }
    }

    template <typename F> bool inFunction(const FunctionDecl *fn, F traverse) {
        llvm::SaveAndRestore saved{in_constant, fn->isConstexpr()};
        // If a virtual call goes through a thunk, Clang evaluates the bounds in the
        // types of the parameters two times. It does not evaluate the ones of a naked
        // function.
        auto method = dyn_cast<CXXMethodDecl>(fn);
        for (auto param : fn->parameters())
            add(param->getOriginalType(),
                in_constant || fn->hasAttr<NakedAttr>() ||
                    (method && method->isVirtual()));
        return traverse();
    }
    bool TraverseDecl(Decl *decl) {
        auto fn = dyn_cast_or_null<FunctionDecl>(decl);
        if (!fn || !fn->doesThisDeclarationHaveABody())
            return RecursiveASTVisitor::TraverseDecl(decl);
        return inFunction(
            fn, [&] { return RecursiveASTVisitor::TraverseDecl(decl); });
    }
    bool TraverseLambdaExpr(LambdaExpr *lambda) {
        return inFunction(lambda->getCallOperator(), [&] {
            return RecursiveASTVisitor::TraverseLambdaExpr(lambda);
        });
    }

    bool TraverseStmtExpr(StmtExpr *expr) {
        llvm::SaveAndRestore saved{in_constant, true};
        return RecursiveASTVisitor::TraverseStmtExpr(expr);
    }

    // GCC evaluates the bounds in the type of the loop variable one time,
    // before the loop.
    bool VisitCXXForRangeStmt(CXXForRangeStmt *loop) {
        loop_variables.insert(loop->getLoopVariable());
        return true;
    }
    bool VisitVarDecl(VarDecl *decl) {
        if (!isa<ParmVarDecl>(decl) && !loop_variables.contains(decl))
            add(decl->getType(), in_constant);
        return true;
    }
    bool VisitTypedefNameDecl(TypedefNameDecl *decl) {
        add(decl->getUnderlyingType(), in_constant);
        return true;
    }
};

// Whether [bound] is the name of a local variable. GCC and Clang agree on such a
// bound, also if only one of them evaluates it.
bool isLocalVariable(const Expr *bound) {
    auto ref = dyn_cast<DeclRefExpr>(bound->IgnoreParenImpCasts());
    auto var = ref ? dyn_cast<VarDecl>(ref->getDecl()) : nullptr;
    return var && var->hasLocalStorage() &&
           !ref->refersToEnclosingVariableOrCapture() &&
           !var->getType().isVolatileQualified() &&
           var->getType()->isIntegralOrEnumerationType();
}

} // namespace

void checkVlaBounds(ASTContext &context) {
    std::vector<const Expr *> bounds;
    for (auto type : context.getTypes())
        if (auto vla = dyn_cast<VariableArrayType>(type))
            if (auto bound = vla->getSizeExpr();
                bound && !isLocalVariable(bound))
                bounds.push_back(bound);
    if (bounds.empty())
        return;
    DeclaredBounds visitor;
    visitor.TraverseAST(context);
    for (auto bound : bounds)
        if (!visitor.declared.contains(bound) ||
            visitor.refused.contains(bound)) {
            logging::fatal()
                << loc::addr(loc::of(bound), context)
                << ": error: cpp2v does not support this array bound: GCC and "
                   "Clang can evaluate it differently (SkyLabsAI/BRiCk#793)\n";
            logging::die();
        }
}
