/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "AsmAnalysis.hpp"
#include "Location.hpp"
#include "Logging.hpp"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Basic/SourceManager.h"
#include <string>
#include <vector>

using namespace clang;

StringRef asm_analysis::registerOf(const VarDecl &decl) {
    if (decl.getStorageClass() == SC_Register)
        if (auto label = decl.getAttr<AsmLabelAttr>())
            return label->getLabel();
    return "";
}

StringRef asm_analysis::operandRegister(const Expr *expr) {
    expr = expr->IgnoreParens();
    if (auto cast = dyn_cast<ImplicitCastExpr>(expr))
        if (cast->getCastKind() == CK_LValueToRValue)
            expr = cast->getSubExpr()->IgnoreParens();
    if (auto ref = dyn_cast<DeclRefExpr>(expr))
        if (auto var = dyn_cast<VarDecl>(ref->getDecl()))
            if (!var->getType().isConstQualified() &&
                !var->getType()->isReferenceType() &&
                !ref->refersToEnclosingVariableOrCapture())
                return registerOf(*var);
    return "";
}

namespace {

struct BlockFinder : RecursiveASTVisitor<BlockFinder> {
    bool shouldVisitTemplateInstantiations() const { return true; }
    bool shouldVisitImplicitCode() const { return true; }

    const SourceManager &sources;
    const std::string clang_headers;
    BlockFinder(const SourceManager &sources, StringRef resource_dir)
        : sources{sources}, clang_headers{(resource_dir + "/include/").str()} {}

    // The functions in the headers of Clang, for example in <immintrin.h>, if the
    // program does not use them. GCC does not compile these functions: it has its
    // own headers.
    bool TraverseDecl(Decl *decl) {
        auto fn = dyn_cast_or_null<FunctionDecl>(decl);
        if (fn && !fn->isReferenced() &&
            sources.getFilename(sources.getExpansionLoc(fn->getLocation()))
                .starts_with(clang_headers))
            return true;
        return RecursiveASTVisitor::TraverseDecl(decl);
    }

    const GCCAsmStmt *found{nullptr};
    // A block without outputs is volatile, and so is `asm goto`.
    bool VisitGCCAsmStmt(GCCAsmStmt *stmt) {
        if (!stmt->isVolatile() && stmt->getNumOutputs() != 0 &&
            !stmt->isAsmGoto())
            found = stmt;
        return !found;
    }
};

} // namespace

void asm_analysis::refuseNonVolatileBlocks(ASTContext &ctxt,
                                           StringRef resource_dir) {
    BlockFinder finder{ctxt.getSourceManager(), resource_dir};
    finder.TraverseAST(ctxt);
    // The visitor does not find a lambda that only a type contains, for example
    // in `template<class T> using L = decltype([](T x) { ... });`.
    std::vector<CXXRecordDecl *> lambdas;
    for (auto type : ctxt.getTypes())
        if (auto record = type->getAsCXXRecordDecl();
            record && isa<RecordType>(type) && record->isLambda())
            lambdas.push_back(record);
    for (auto lambda : lambdas)
        finder.TraverseDecl(lambda);
    if (auto block = finder.found) {
        logging::fatal()
            << loc::addr(loc::of(block), ctxt)
            << ": error: cpp2v does not support this assembly block, because it "
               "is not volatile: GCC can execute it where the program does not. "
               "Make it volatile, or use --assume-movable-asm "
               "(SkyLabsAI/BRiCk#800)\n";
        logging::die();
    }
}
