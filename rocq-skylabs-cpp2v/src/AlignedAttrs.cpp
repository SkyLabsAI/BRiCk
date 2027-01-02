/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "AlignedAttrs.hpp"
#include "ClangPrinter.hpp"
#include "Logging.hpp"
#include <clang/AST/ASTContext.h>
#include <clang/AST/Attr.h>
#include <clang/AST/DeclCXX.h>
#include <clang/AST/DeclTemplate.h>
#include <clang/AST/ExprCXX.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/AST/TypeLoc.h>
#include <clang/Basic/Version.inc>
#include <clang/Lex/Preprocessor.h>
#include <clang/Lex/PreprocessorOptions.h>
#include <llvm/ADT/MapVector.h>
#include <llvm/Support/SaveAndRestore.h>

using namespace clang;

namespace {

struct AlignedToken {
    // The name of the attribute, and its scope in <<[[gnu::aligned(1)]]>>.
    SourceLocation name, scope;
    // Whether <<vector_size>> comes after it, with no semicolon or brace between
    // them. If both are for one typedef, GCC ignores the alignment.
    bool beforeVectorSize{false};
};
std::vector<AlignedToken> alignedTokens;
bool hasAlignas;

class TokenWatcher {
    // The number of open parentheses in <<__attribute__((...))>>, plus one.
    unsigned gnu{0};
    // The number of open brackets and parentheses in <<[[...]]>>.
    unsigned cxx{0};
    bool afterBracket{false};
    SourceLocation scope;
    // The first token in [alignedTokens] after the last semicolon or brace.
    size_t first{0};

    static bool isName(const Token &tok, StringRef name) {
        if (!tok.is(tok::identifier))
            return false;
        auto spelling = tok.getIdentifierInfo()->getName();
        return spelling == name ||
               (spelling.consume_front("__") && spelling.consume_back("__") &&
                spelling == name);
    }

public:
    void operator()(const Token &tok) {
        const bool open = tok.isOneOf(tok::l_paren, tok::l_square);
        const bool close = tok.isOneOf(tok::r_paren, tok::r_square);
        if (tok.is(tok::kw___attribute)) {
            gnu = 1;
        } else if (gnu) {
            if (tok.is(tok::l_paren))
                ++gnu;
            else if (tok.is(tok::r_paren))
                gnu = gnu == 2 ? 0 : gnu - 1;
        } else if (cxx) {
            cxx += open ? 1 : close ? -1 : 0;
        } else if (afterBracket && tok.is(tok::l_square)) {
            cxx = 2;
            scope = SourceLocation();
        }
        afterBracket = tok.is(tok::l_square);
        if (tok.isOneOf(tok::semi, tok::l_brace, tok::r_brace))
            first = alignedTokens.size();
        hasAlignas |= tok.isOneOf(tok::kw_alignas, tok::kw__Alignas);
        if (gnu != 3 && cxx != 2)
            return;
        if (cxx == 2 && isName(tok, "gnu"))
            scope = tok.getLocation();
        else if (isName(tok, "aligned"))
            alignedTokens.push_back(
                {tok.getLocation(), cxx == 2 ? scope : SourceLocation()});
        else if (isName(tok, "vector_size"))
            for (size_t i = first; i < alignedTokens.size(); ++i)
                alignedTokens[i].beforeVectorSize = true;
    }
};

class Check : public RecursiveASTVisitor<Check> {
    const ASTContext &ctxt;
    const SourceManager &sm;
    // The locations of the attributes in the AST.
    llvm::DenseSet<SourceLocation> known;
    // The locations of the attributes that come before <<vector_size>>.
    llvm::DenseSet<SourceLocation> beforeVectorSize;
    // A typedef that changes an alignment, and a declaration with an attribute.
    const TypedefNameDecl *changedTypedef{nullptr};
    const NamedDecl *attributed{nullptr};
    // The expressions in concepts and in the signatures of templates that can have
    // another value with a changed typedef, or with an attribute (see
    // [inSignature]).
    SmallVector<const Expr *> typedefDependent, attributeDependent;
    // The location of the innermost declaration that has one.
    SourceLocation current;
    // The innermost declaration, and whether this is in its body, in a concept, and
    // in a lambda in a signature.
    const Decl *innermost{nullptr};
    bool inBody{false}, inConcept{false}, inSignatureLambda{false};
    // The results of [usesAligned].
    mutable llvm::DenseMap<const Stmt *, bool> usesAlignedCache;

public:
    // The first error at each location.
    llvm::MapVector<SourceLocation, std::string> errors;

    Check(const ASTContext &ctxt)
        : ctxt{ctxt}, sm{ctxt.getSourceManager()} {}

    void run() {
        for (const auto &t : alignedTokens)
            if (t.beforeVectorSize)
                beforeVectorSize.insert(t.scope.isValid() ? t.scope : t.name);
        TraverseAST(const_cast<ASTContext &>(ctxt));
        for (const auto &t : alignedTokens)
            if (!known.contains(t.name) &&
                !(t.scope.isValid() && known.contains(t.scope)))
                error(t.name, "a compiler ignores it");
        const auto elsewhere = [&](const auto &exprs, const NamedDecl *decl) {
            if (decl)
                for (const auto *e : exprs)
                    error(e->getExprLoc(),
                          "test of an alignment in a concept or in the signature "
                          "of a template, and " +
                              decl->getQualifiedNameAsString() +
                              " has an attribute");
        };
        elsewhere(typedefDependent, changedTypedef);
        elsewhere(attributeDependent, changedTypedef);
        elsewhere(attributeDependent, attributed);
    }

private:
    void error(SourceLocation loc, const llvm::Twine &msg) {
        errors.insert({loc.isValid() ? loc : current, msg.str()});
    }
    bool before(SourceLocation a, SourceLocation b) const {
        return sm.isBeforeInTranslationUnit(a, b);
    }

    // Where a type occurs: as the type of an object, of a member, or of the
    // object that a pointer points to.
    enum class Use { Object, Member, Pointee };

    // Whether each typedef in [t] that changes an alignment has a supported use.
    // With [deduced], no use is supported: GCC ignores the typedef if the type
    // comes from <<auto>>, from an alias template or from an expression.
    bool supported(QualType t, Use use, bool deduced = false) const {
        while (!t.isNull() && !t->isDependentType()) {
            const auto *ty = t.getTypePtr();
            if (auto tt = dyn_cast<TypedefType>(ty)) {
                const auto under = tt->getDecl()->getUnderlyingType();
                if (!tt->getDecl()->hasAttr<AlignedAttr>()) {
                    t = under;
                    continue;
                }
                if (!under->isObjectType() || under->isIncompleteType())
                    return false;
                const uint64_t align = tt->getDecl()->getMaxAlignment();
                // cpp2v supports no object of a vector type. The x86 headers have
                // functions with a parameter of such a typedef.
                if (align != naturalAlign(under) && under->isVectorType())
                    return !deduced;
                if (align > naturalAlign(under) ||
                    (align < naturalAlign(under) &&
                     (deduced || use == Use::Object || !under->isScalarType() ||
                      under->isMemberPointerType())))
                    return false;
                // No other typedef gives [under] an alignment.
                return supported(under, Use::Object, deduced);
            }
            if (isa<PointerType>(ty)) {
                t = ty->getPointeeType();
                use = Use::Pointee;
                continue;
            }
            if (isa<ReferenceType, MemberPointerType>(ty)) {
                t = ty->getPointeeType();
                use = Use::Object;
                continue;
            }
            if (auto array = dyn_cast<ArrayType>(ty)) {
                t = array->getElementType();
                if (!isa<ConstantArrayType>(ty))
                    use = Use::Object;
                continue;
            }
            if (auto ft = dyn_cast<FunctionType>(ty)) {
                if (auto proto = dyn_cast<FunctionProtoType>(ft))
                    for (auto p : proto->param_types())
                        if (!supported(p, Use::Object, deduced))
                            return false;
                t = ft->getReturnType();
                use = Use::Object;
                continue;
            }
            // The type of an expression in an alias template: Clang keeps the
            // expression for each use.
            const Expr *expr = nullptr;
            if (auto *dt = dyn_cast<DecltypeType>(ty))
                expr = dt->getUnderlyingExpr();
            else if (auto *te = dyn_cast<TypeOfExprType>(ty))
                expr = te->getUnderlyingExpr();
            if (expr && usesAligned(expr))
                return false;
            // [AdjustedType] is the type of an array parameter.
            if (!isa<UsingType, ParenType, AttributedType, MacroQualifiedType,
                     AdjustedType, TemplateSpecializationType>(ty)
#if CLANG_VERSION_MAJOR < 22
                && !isa<ElaboratedType>(ty)
#endif
            )
                deduced = true;
            const auto next = t.getSingleStepDesugaredType(ctxt);
            if (next == t)
                break;
            t = next;
        }
        return true;
    }
    uint64_t naturalAlign(QualType t) const {
        return ctxt.getTypeAlign(t.getCanonicalType());
    }
    // Whether [t] has a typedef that changes an alignment.
    bool aligned(QualType t) const {
        return !supported(t, Use::Object, true);
    }
    // Whether [t], or the type of a part of it, has such a typedef or an attribute.
    bool hasAlignment(QualType t) const {
        llvm::SmallPtrSet<const Decl *, 16> seen;
        SmallVector<QualType> todo{t};
        while (!todo.empty()) {
            const auto next = todo.pop_back_val();
            if (aligned(next))
                return true;
            auto *record = ctxt.getBaseElementType(next)->getAsCXXRecordDecl();
            if (!record || !record->hasDefinition() ||
                !seen.insert(record->getDefinition()).second)
                continue;
            if (record->hasAttr<AlignedAttr>())
                return true;
            for (auto *field : record->fields()) {
                if (field->hasAttr<AlignedAttr>())
                    return true;
                todo.push_back(field->getType());
            }
            for (auto &base : record->bases())
                todo.push_back(base.getType());
        }
        return false;
    }
    // Whether [pred] holds for an expression in [s]. Clang shares the operands of
    // some expressions, for example <<a ?: b>>.
    static bool anyExpr(const Stmt *s, llvm::function_ref<bool(const Expr *)> pred) {
        llvm::SmallPtrSet<const Stmt *, 16> seen;
        SmallVector<const Stmt *, 16> todo{s};
        while (!todo.empty()) {
            const auto *next = todo.pop_back_val();
            if (!next || !seen.insert(next).second)
                continue;
            if (auto *e = dyn_cast<Expr>(next); e && pred(e))
                return true;
            if (auto *value = dyn_cast<OpaqueValueExpr>(next))
                todo.push_back(value->getSourceExpr());
            llvm::append_range(todo, next->children());
        }
        return false;
    }
    bool usesAligned(const Stmt *s) const {
        if (auto it = usesAlignedCache.find(s); it != usesAlignedCache.end())
            return it->second;
        return usesAlignedCache[s] = anyExpr(
                   s, [&](const Expr *e) { return aligned(e->getType()); });
    }
    // Whether [s] names a variable, a function or a member with an attribute, also
    // on another declaration of it or of its template.
    static bool usesAttribute(const Stmt *s) {
        return anyExpr(s, [](const Expr *e) {
            const ValueDecl *decl = nullptr;
            if (auto *ref = dyn_cast<DeclRefExpr>(e))
                decl = ref->getDecl();
            else if (auto *member = dyn_cast<MemberExpr>(e))
                decl = member->getMemberDecl();
            const auto hasAttr = [](const ValueDecl *d) {
                return d && llvm::any_of(d->redecls(), [](const Decl *d) {
                           return d->hasAttr<AlignedAttr>();
                       });
            };
            auto *var = dyn_cast_or_null<VarDecl>(decl);
            auto *fn = dyn_cast_or_null<FunctionDecl>(decl);
            return hasAttr(decl) ||
                   hasAttr(var ? var->getTemplateInstantiationPattern()
                               : nullptr) ||
                   hasAttr(fn ? fn->getTemplateInstantiationPattern() : nullptr);
        });
    }

    // The alignments that the typedefs in [t] give to [t], and to the types of its
    // pointee, its elements, its result and its parameters. 0 is the natural one.
    void alignments(QualType t, SmallVectorImpl<uint64_t> &out) const {
        const TypedefNameDecl *decl = nullptr;
        for (;;) {
            if (auto *tt = dyn_cast<TypedefType>(t.getTypePtr());
                tt && !decl && tt->getDecl()->hasAttr<AlignedAttr>())
                decl = tt->getDecl();
            const auto next = t.getSingleStepDesugaredType(ctxt);
            if (next == t)
                break;
            t = next;
        }
        out.push_back(decl ? alignment(*decl) : 0);
        if (auto *array = ctxt.getAsArrayType(t)) {
            alignments(array->getElementType(), out);
        } else if (auto *ft = dyn_cast<FunctionType>(t.getTypePtr())) {
            alignments(ft->getReturnType(), out);
            if (auto *proto = dyn_cast<FunctionProtoType>(ft))
                for (auto p : proto->param_types())
                    alignments(p, out);
        } else if (!t->getPointeeType().isNull()) {
            alignments(t->getPointeeType(), out);
        }
    }
    // The alignment that the typedef [decl] gives, or 0 if it is the natural one.
    // If it depends on a template parameter, a number for [decl].
    uint64_t alignment(const TypedefNameDecl &decl) const {
        for (const auto *attr : decl.specific_attrs<AlignedAttr>())
            if (attr->isAlignmentDependent())
                return reinterpret_cast<uintptr_t>(decl.getCanonicalDecl());
        const auto t = decl.getUnderlyingType();
        const uint64_t align = decl.getMaxAlignment();
        return !t->isDependentType() && t->isObjectType() &&
                       !t->isIncompleteType() && align == naturalAlign(t)
                   ? 0
                   : align;
    }
    bool sameAlignments(QualType a, QualType b) const {
        SmallVector<uint64_t> as, bs;
        alignments(a, as);
        alignments(b, bs);
        return as == bs;
    }

    void check(SourceLocation loc, QualType t, Use use = Use::Object) {
        if (!supported(t, use))
            error(loc, "use of a typedef");
    }

    // Whether the translation unit only declares [fn], with no definition and no
    // use. The type of [fn] then has no effect on the program. With
    // <<-fno-exceptions>>, <<pthread.h>> has such functions with a parameter
    // <<__pthread_unwind_buf_t *>>, a typedef that raises the alignment of a class.
    static bool onlyDeclared(const FunctionDecl &fn) {
        return !fn.isReferenced() && !fn.isDefined() && !isa<CXXMethodDecl>(fn) &&
               fn.getTemplatedKind() == FunctionDecl::TK_NonTemplate;
    }

    // cpp2v prints the type of one declaration, and an expression can have the
    // type of another one.
    template <typename D> void checkRedeclaration(const D *decl) {
        if (auto *prev = decl->getPreviousDecl();
            prev && !sameAlignments(prev->getType(), decl->getType()))
            error(decl->getLocation(),
                  "declarations with different alignments in the type");
    }

    // Whether [attr] is inside the declarator of [decl], as in
    // <<int *__attribute__((aligned(64))) *x;>>. GCC then gives it to a part of
    // the type, and Clang to the declaration.
    bool inDeclarator(const AlignedAttr &attr, const Decl &decl) const {
        TypeSourceInfo *info = nullptr;
        if (auto *dd = dyn_cast<DeclaratorDecl>(&decl))
            info = dd->getTypeSourceInfo();
        else if (auto *td = dyn_cast<TypedefDecl>(&decl))
            info = td->getTypeSourceInfo();
        // Clang puts <<[[gnu::aligned(1)]]>> in the AST only in the right places.
        if (!info || attr.isCXX11Attribute())
            return false;
        const auto loc = attr.getLocation();
        auto tl = info->getTypeLoc();
        if (before(tl.getEndLoc(), loc) && before(decl.getLocation(), loc))
            return false;
        for (; tl; tl = tl.getNextTypeLoc())
            if (isa<PointerType, ReferenceType, MemberPointerType, ParenType>(
                    tl.getTypePtr()) &&
                before(tl.getLocalSourceRange().getBegin(), loc))
                return true;
        return false;
    }

    // Whether <<vector_size>> can be for the type [t].
    bool hasVector(QualType t) const {
        while (!t.isNull()) {
            if (t->isVectorType())
                return true;
            auto *array = ctxt.getAsArrayType(t);
            t = array ? array->getElementType() : t->getPointeeType();
        }
        return false;
    }

    // Whether this is in a concept or in the signature of a template. Clang
    // computes the values there for each use, and does not keep an AST of them.
    bool inSignature() const {
        if (inSignatureLambda || inConcept)
            return true;
        if (auto *alias = dyn_cast_or_null<TypeAliasDecl>(innermost))
            return alias->getDescribedAliasTemplate();
        return !inBody &&
               isa_and_nonnull<FunctionDecl, ParmVarDecl, TemplateDecl,
                               NonTypeTemplateParmDecl, TemplateTypeParmDecl,
                               ClassTemplatePartialSpecializationDecl,
                               VarTemplatePartialSpecializationDecl>(innermost);
    }
    // Whether the compilers can give the dependent type [t] different alignments
    // for one use of a template. With <<I1 *p>> in the class [T], an example is
    // <<decltype(*T().p + 0)>>.
    bool deducedDependent(QualType t) const {
        bool argument = false;
        while (t->isDependentType()) {
            const auto *ty = t.getTypePtr();
            if (isa<DecltypeType, TypeOfExprType>(ty))
                return true;
            // An argument of an alias template
            argument |= isa<SubstTemplateTypeParmType>(ty);
            auto next = t.getSingleStepDesugaredType(ctxt);
            if (auto *array = dyn_cast<ArrayType>(ty))
                next = array->getElementType();
            else if (auto *ref = dyn_cast<ReferenceType>(ty))
                next = ref->getPointeeType();
            else if (auto *transform = dyn_cast<UnaryTransformType>(ty))
                next = transform->getBaseType();
            if (next == t)
                // The argument of a concept can be the type of an expression:
                // <<requires { { +*p } -> C; }>>.
                return isa<TemplateTypeParmType>(ty) ? inConcept : argument;
            t = next;
        }
        return false;
    }

    // The alignments of the attributes of [decl], also of <<alignas>>.
    bool severalAlignments(const Decl &decl) const {
        std::optional<unsigned> align;
        for (const auto *attr : decl.specific_attrs<AlignedAttr>()) {
            if (attr->isAlignmentDependent())
                return false;
            const auto a = attr->getAlignment(const_cast<ASTContext &>(ctxt));
            if (align && a != *align)
                return true;
            align = a;
        }
        return false;
    }

public:
    bool shouldVisitTemplateInstantiations() const {
        return true;
    }
    bool shouldVisitImplicitCode() const {
        return true;
    }

    bool TraverseDecl(Decl *decl) {
        llvm::SaveAndRestore<SourceLocation> saveCurrent(current);
        llvm::SaveAndRestore<const Decl *> saveInnermost(innermost, decl);
        llvm::SaveAndRestore<bool> saveBody(inBody, false);
        llvm::SaveAndRestore<bool> saveConcept(
            inConcept, inConcept || isa_and_nonnull<ConceptDecl>(decl));
        if (decl && decl->getLocation().isValid())
            current = decl->getLocation();
        return RecursiveASTVisitor::TraverseDecl(decl);
    }
    bool TraverseCompoundStmt(CompoundStmt *s) {
        llvm::SaveAndRestore<bool> save(inBody, true);
        return RecursiveASTVisitor::TraverseCompoundStmt(s);
    }
    bool TraverseLambdaExpr(LambdaExpr *e) {
        llvm::SaveAndRestore<bool> save(inSignatureLambda, inSignature());
        return RecursiveASTVisitor::TraverseLambdaExpr(e);
    }
    bool TraverseConstructorInitializer(CXXCtorInitializer *init) {
        llvm::SaveAndRestore<bool> save(inBody, true);
        return RecursiveASTVisitor::TraverseConstructorInitializer(init);
    }

    // Attributes

    bool VisitDecl(Decl *decl) {
        if (!attributed && decl->hasAttr<AlignedAttr>() && !isa<TypedefNameDecl>(decl))
            attributed = dyn_cast<NamedDecl>(decl);
        for (const auto *attr : decl->specific_attrs<AlignedAttr>()) {
            if (!attr->isAlignmentExpr() && attr->getAlignmentType())
                check(attr->getLocation(), attr->getAlignmentType()->getType());
            if (attr->isAlignas())
                continue;
            known.insert(attr->getLocation());
            if (auto *td = dyn_cast<TypedefDecl>(decl);
                td && beforeVectorSize.contains(attr->getLocation()) &&
                hasVector(td->getUnderlyingType()) && alignment(*td) != 0)
                error(attr->getLocation(), "a compiler ignores it");
            if (inDeclarator(*attr, *decl))
                error(attr->getLocation(),
                      "inside a declarator");
        }
        return true;
    }

    bool VisitTypedefNameDecl(TypedefNameDecl *decl) {
        if (auto *alias = dyn_cast<TypeAliasDecl>(decl);
            alias && alias->getDescribedAliasTemplate() &&
            decl->hasAttr<AlignedAttr>())
            error(decl->getLocation(), "on an alias template");
        if (!changedTypedef && decl->hasAttr<AlignedAttr>() && alignment(*decl) != 0)
            changedTypedef = decl;
        if (severalAlignments(*decl))
            error(decl->getLocation(), "several alignments of a typedef");
        const TypedefNameDecl *prev = decl->getPreviousDecl();
        if (auto *alias = dyn_cast<TypeAliasDecl>(decl))
            if (auto *t = alias->getDescribedAliasTemplate();
                t && t->getPreviousDecl())
                prev = t->getPreviousDecl()->getTemplatedDecl();
        if (prev && (alignment(*prev) != alignment(*decl) ||
                     !sameAlignments(prev->getUnderlyingType(),
                                     decl->getUnderlyingType())))
            error(decl->getLocation(),
                  "declarations of a typedef with different alignments");
        if (decl->isTemplated() || decl->getUnderlyingType()->isDependentType())
            return true;
        // The type without the attribute <<mode>>
        if (decl->hasAttr<ModeAttr>())
            check(decl->getLocation(), decl->getTypeSourceInfo()->getType());
        return true;
    }

    bool VisitEnumDecl(EnumDecl *decl) {
        if (decl->hasAttr<AlignedAttr>())
            error(decl->getLocation(), "on an enumeration");
        if (!decl->getIntegerType().isNull())
            check(decl->getLocation(), decl->getIntegerType());
        return true;
    }

    bool VisitCXXRecordDecl(CXXRecordDecl *decl) {
        if (severalAlignments(*decl))
            error(decl->getLocation(), "several alignments of a class");
        if (decl->isThisDeclarationADefinition())
            for (const auto &base : decl->bases())
                check(base.getBeginLoc(), base.getType());
        // GCC ignores an attribute that is not in the template:
        // <<template struct __attribute__((aligned(64))) W<int>;>>
        if (auto *spec = dyn_cast<ClassTemplateSpecializationDecl>(decl);
            spec && spec->hasAttr<AlignedAttr>())
            if (auto *pattern = spec->getTemplateInstantiationPattern())
                for (const auto *attr : spec->specific_attrs<AlignedAttr>())
                    if (llvm::none_of(pattern->specific_attrs<AlignedAttr>(),
                                      [&](const auto *a) {
                                          return a->getLocation() ==
                                                 attr->getLocation();
                                      }))
                        error(attr->getLocation(),
                              "on an explicit instantiation");
        return true;
    }

    // The tokens of a module are not in the translation unit.
    bool VisitImportDecl(ImportDecl *decl) {
        error(decl->getLocation(), "a module can have an attribute that Clang "
                                   "ignores");
        return true;
    }

    // Uses of typedefs

    bool VisitFieldDecl(FieldDecl *field) {
        // The compilers do not always give the copy of a variable in a closure
        // the type of the variable.
        auto *record = dyn_cast<CXXRecordDecl>(field->getParent());
        if (field->isBitField() && field->hasAttr<AlignedAttr>())
            error(field->getLocation(), "on a bit-field");
        const bool plain = !field->isBitField() &&
                           !field->hasAttr<NoUniqueAddressAttr>() &&
                           !(record && record->isLambda());
        check(field->getLocation(), field->getType(),
              plain ? Use::Member : Use::Object);
        return true;
    }
    bool VisitVarDecl(VarDecl *var) {
        auto *fn = isa<ParmVarDecl>(var)
                       ? dyn_cast<FunctionDecl>(var->getDeclContext())
                       : nullptr;
        if (!fn || !onlyDeclared(*fn))
            check(var->getLocation(), var->getType());
        checkRedeclaration(var);
        return true;
    }
    // GCC gives the copy of an array the type of an operand of the initializer,
    // for example in <<auto [x] = c ? s.a : b;>>.
    bool VisitDecompositionDecl(DecompositionDecl *decl) {
        if (decl->getType()->isArrayType() && usesAligned(decl->getInit()))
            error(decl->getLocation(),
                  "structured binding of an array that uses such a typedef");
        return true;
    }
    bool VisitFunctionDecl(FunctionDecl *fn) {
        if (!onlyDeclared(*fn))
            check(fn->getLocation(), fn->getType());
        checkRedeclaration(fn);
        // The visitor does not look at <<explicit(...)>>.
        return TraverseStmt(ExplicitSpecifier::getFromDecl(fn).getExpr());
    }
    bool VisitLambdaExpr(LambdaExpr *lambda) {
        for (auto *field : lambda->getLambdaClass()->fields())
            VisitFieldDecl(field);
        return true;
    }
    bool VisitExplicitCastExpr(ExplicitCastExpr *e) {
        // A cast that only changes qualifiers, for example in the implicit
        // assignment of a member <<volatile I1 a[2]>>. GCC makes a temporary for
        // <<R{x}>> with a reference type [R].
        const auto from = e->getSubExprAsWritten()->getType();
        const auto to = e->getTypeAsWritten();
        if (to->isReferenceType() && !isa<CXXFunctionalCastExpr>(e) &&
            ctxt.hasSimilarType(from, to.getNonReferenceType()) &&
            sameAlignments(from, to.getNonReferenceType()))
            return true;
        check(e->getExprLoc(), e->getTypeAsWritten());
        return true;
    }
    // A class prvalue, such as <<S1(1, 2)>> or a call. In a template, some
    // initializers have no type.
    bool VisitExpr(Expr *e) {
        const auto t = e->getType();
        if (e->isPRValue() && !t.isNull() && t->isRecordType())
            check(e->getExprLoc(), t);
        return true;
    }
    bool VisitCXXNewExpr(CXXNewExpr *e) {
        check(e->getExprLoc(), e->getAllocatedType());
        return true;
    }
    bool VisitCXXDeleteExpr(CXXDeleteExpr *e) {
        check(e->getExprLoc(), e->getDestroyedType());
        return true;
    }
    bool VisitVAArgExpr(VAArgExpr *e) {
        check(e->getExprLoc(), e->getType());
        return true;
    }
    // An atomic access needs the natural alignment.
    bool VisitAtomicExpr(AtomicExpr *e) {
        if (aligned(e->getPtr()->getType()))
            error(e->getExprLoc(), "atomic operation with such a typedef");
        return true;
    }
    bool VisitUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr *e) {
        if (e->getKind() != UETT_AlignOf && e->getKind() != UETT_PreferredAlignOf)
            return true;
        check(e->getExprLoc(), e->getTypeOfArgument());
        if (inSignature()) {
            if (e->isArgumentType() ? deducedDependent(e->getArgumentType())
                                    : e->getArgumentExpr()->isTypeDependent())
                (e->isArgumentType() ? typedefDependent : attributeDependent)
                    .push_back(e);
        }
        // GCC does not always use the attribute of a variable or a member.
        if (!e->isArgumentType() &&
            (usesAligned(e->getArgumentExpr()) ||
             usesAttribute(e->getArgumentExpr())))
            error(e->getExprLoc(), "alignof an expression with the attribute");
        return true;
    }
    // The compilers compare different alignments.
    bool VisitTypeTraitExpr(TypeTraitExpr *e) {
        if (e->getTrait() != BTT_IsLayoutCompatible)
            return true;
        if (e->isValueDependent()) {
            if (inSignature())
                attributeDependent.push_back(e);
        } else if (llvm::any_of(e->getArgs(), [&](auto *arg) {
                       return hasAlignment(arg->getType());
                   })) {
            error(e->getExprLoc(), "comparison of layouts");
        }
        return true;
    }
    // Clang allocates the temporary of <<f((int)*p)>> at the type of <<*p>>.
    bool VisitMaterializeTemporaryExpr(MaterializeTemporaryExpr *e) {
        SmallVector<const Expr *, 2> commas;
        SmallVector<SubobjectAdjustment, 2> adjustments;
        check(e->getExprLoc(), e->getType());
        check(e->getExprLoc(), e->getSubExpr()
                                   ->skipRValueSubobjectAdjustments(
                                       commas, adjustments)
                                   ->getType());
        return true;
    }
    // GCC gives an expression another type than Clang in many cases, for example
    // <<c ? *p : i>>.
    bool VisitDecltypeTypeLoc(DecltypeTypeLoc tl) {
        if (usesAligned(tl.getUnderlyingExpr()))
            error(tl.getBeginLoc(), "decltype of an expression with such a "
                                    "typedef");
        return true;
    }
    bool VisitTypeOfExprTypeLoc(TypeOfExprTypeLoc tl) {
        if (usesAligned(tl.getUnderlyingExpr()))
            error(tl.getBeginLoc(), "typeof an expression with such a typedef");
        return true;
    }
    // GCC ignores the typedef. Clang uses it in an alias template and in a
    // concept, for example in <<template <class T> using A = char[alignof(T)];>>.
    bool TraverseTemplateArgumentLoc(const TemplateArgumentLoc &arg) {
        if (arg.getArgument().getKind() == TemplateArgument::Type &&
            aligned(arg.getArgument().getAsType()))
            error(arg.getLocation(), "typedef as a template argument");
        // The type of a parameter <<template <auto P>>>
        if (arg.getArgument().getKind() == TemplateArgument::Expression)
            if (auto *e = arg.getSourceExpression();
                e && aligned(e->IgnoreImplicit()->getType()))
                error(arg.getLocation(), "typedef in a template argument");
        return RecursiveASTVisitor::TraverseTemplateArgumentLoc(arg);
    }
};

} // namespace

void recordAlignedAttrs(Preprocessor &pp) {
    alignedTokens.clear();
    hasAlignas = false;
    pp.setTokenWatcher(TokenWatcher());
    if (!pp.getPreprocessorOpts().ImplicitPCHInclude.empty()) {
        logging::fatal() << "error: unsupported precompiled header: cpp2v does not "
                            "see the aligned attributes that Clang ignores in it.\n";
        logging::die();
    }
}

void checkAlignedAttrs(ASTContext &ctxt) {
    if (alignedTokens.empty() && !hasAlignas && !ctxt.getExternalSource())
        return;
    Check check(ctxt);
    check.run();
    if (check.errors.empty())
        return;
    auto errors = check.errors.takeVector();
    const auto &sm = ctxt.getSourceManager();
    llvm::stable_sort(errors, [&](const auto &a, const auto &b) {
        return sm.isBeforeInTranslationUnit(a.first, b.first);
    });
    for (const auto &[loc, msg] : errors)
        logging::fatal() << sm.getExpansionLoc(loc).printToString(sm)
                         << ": error: unsupported aligned attribute: " << msg << "\n";
    logging::fatal()
        << "cpp2v supports a typedef that lowers the alignment of a scalar type "
           "only as the target of a pointer and as the type of a member. See "
           "<<AlignedAttrs.hpp>>.\n";
    logging::die();
}
