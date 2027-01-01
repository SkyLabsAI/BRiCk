/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "AsmAnalysis.hpp"
#include "clang/AST/Attr.h"
#include "clang/AST/ExprCXX.h"
#include "clang/Basic/SourceManager.h"
#include <string>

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
