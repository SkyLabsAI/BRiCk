/*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "Assert.hpp"
#include "ClangPrinter.hpp"
#include "CoqPrinter.hpp"
#include "Formatter.hpp"
#include "Logging.hpp"
#include "Template.hpp"
#include <clang/AST/ASTContext.h>
#include <clang/AST/Attr.h>
#include <clang/AST/DeclCXX.h>
#include <clang/AST/ExprCXX.h>
#include <clang/AST/NestedNameSpecifier.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Basic/Version.inc>
#include <clang/Frontend/CompilerInstance.h>
#include <llvm/ADT/SmallVector.h>
#include <llvm/Support/ErrorHandling.h>
#include <algorithm>
#include <optional>

using namespace clang;

const TemplateDecl *recoverTemplate(const Decl &decl) {
    if (auto td = dyn_cast<TemplateDecl>(&decl))
        return td;
    if (auto rd = dyn_cast<CXXRecordDecl>(&decl))
        return rd->getDescribedClassTemplate();
    if (auto fd = dyn_cast<FunctionDecl>(&decl))
        return fd->getDescribedFunctionTemplate();
    if (auto td = dyn_cast<TypeAliasDecl>(&decl))
        return td->getDescribedAliasTemplate();
    if (auto vd = dyn_cast<VarDecl>(&decl))
        return vd->getDescribedVarTemplate();
    return nullptr;
}

static const char *templateArgumentKindName(TemplateArgument::ArgKind kind) {
#define CASE(k)                                                                \
    case TemplateArgument::ArgKind::k:                                         \
        return #k;
    switch (kind) {
        CASE(Null)
        CASE(Type)
        CASE(Declaration)
        CASE(NullPtr)
        CASE(Integral)
#if CLANG_VERSION_MAJOR >= 18
        CASE(StructuralValue)
#endif
        CASE(Template)
        CASE(TemplateExpansion)
        CASE(Expression)
        CASE(Pack)
    default:
        return "<unknown>";
    }
#undef CASE
}

namespace structured {

using ParameterLists =
    SmallVector<std::pair<const TemplateParameterList *, loc::loc>>;

// Returns the total length of lists appended to dest
static unsigned collectParameterLists(const Decl &decl,
                                      const ASTContext &context,
                                      ParameterLists &dest) {
    auto n = 0;
    if (auto ctx = decl.getDeclContext()) {
        auto loc = loc::of(decl);
        auto &cdecl = cast<const Decl>(*ctx);
        n += collectParameterLists(cdecl, context, dest);
        if (auto td = recoverTemplate(decl)) {
            if (auto params = td->getTemplateParameters()) {
                n += params->size();
                dest.push_back(std::make_pair(params, loc));
            } else {
                // TODO: Drop this function
                // and instead emit a marker
                // like `?null`.
                locfree_warn(decl, context,
                             "collectParameterLists "
                             "ignoring template with null "
                             "parameter list");
            }
        }
    }
    return n;
}

static raw_ostream &printTemplateParameterNames(raw_ostream &os,
                                                const Decl &decl,
                                                const ASTContext &context) {
    ParameterLists lists;
    auto n = collectParameterLists(decl, context, lists);
    if (!lists.empty()) {
        auto &policy = context.getPrintingPolicy();
        os << '<';
        for (auto [params, loc] : lists) {
            for (auto param : params->asArray()) {
                param->printName(os, policy);
                if (--n)
                    os << ", ";
            }
        }
        os << '>';
    }
    return os;
}

static raw_ostream &printFunctionParameterTypes(raw_ostream &os,
                                                const FunctionDecl &decl,
                                                const PrintingPolicy &policy) {
    os << '(';
    auto ps = decl.parameters();
    for (size_t i = 0; i < ps.size(); i++) {
        if (auto vd = ps[i])
            vd->getType().print(os, policy);
        else
            os << "?null";
        if (i + 1 < ps.size())
            os << ", ";
    }
    os << ')';
    return os;
}

const FunctionDecl *recoverFunction(const Decl &decl) {
    if (auto fd = dyn_cast<FunctionDecl>(&decl))
        return fd;
    if (auto td = dyn_cast<FunctionTemplateDecl>(&decl))
        return td->getTemplatedDecl();
    return nullptr;
}

static raw_ostream &
printFunctionQualifiersForDiagnostics(raw_ostream &os,
                                      const FunctionDecl &decl) {
    if (auto md = dyn_cast<CXXMethodDecl>(&decl)) {
        if (md->isConst()) {
            os << " const";
        }
        if (md->isVolatile()) {
            os << " volatile";
        }
        switch (md->getRefQualifier()) {
        case RefQualifierKind::RQ_LValue:
            os << " &";
            break;
        case RefQualifierKind::RQ_RValue:
            os << " &&";
            break;
        default:
            break;
        }
    }
    return os;
}

raw_ostream &printNameForDiagnostics(raw_ostream &os, const NamedDecl &decl,
                                     const ASTContext &context) {
    printTemplateParameterNames(os, decl, context);
    auto &policy = context.getPrintingPolicy();
    decl.getNameForDiagnostic(os, policy, true);
    // TODO: Make template arguments explicit in all cases?
    if (auto fd = recoverFunction(decl)) {
        printFunctionParameterTypes(os, *fd, policy);
        printFunctionQualifiersForDiagnostics(os, *fd);
    }
    return os;
}
} // namespace structured

static raw_ostream &fatal(ClangPrinter &cprint, loc::loc loc) {
    cprint.debug_dump(loc);
    return cprint.error_prefix(logging::fatal(), loc) << "error: ";
}

static raw_ostream &warning(ClangPrinter &cprint, loc::loc loc,
                            bool dump = true) {
    if (dump)
        cprint.debug_dump(loc);
    return cprint.error_prefix(logging::unsupported(), loc) << "warning: ";
}

static raw_ostream &unsupported(ClangPrinter &cprint, loc::loc loc,
                                bool dump = true) {
    return warning(cprint, loc, dump) << "unsupported ";
}

static ref<const Decl> toDecl(const DeclContext &ctx, ClangPrinter &cprint,
                              loc::loc loc) {
    if (auto p = dyn_cast<Decl>(&ctx))
        return ref{*p};
    else {
        fatal(cprint, loc) << "declaration context of kind "
                           << ctx.getDeclKindName() << " not a declaration\n";
        logging::die();
    }
}

namespace structured {

/*
We classify declaration contexts into

- _global_ contexts (translation units, implicit in `Nglobal`)
- _scope_ contexts (these show up under `Nscoped`)
- _ignorable_ contexts (these are suppressed in `Nscoped`)

Anonymous indices count unnamed declarations in the nearest non-ignorable
context. At namespace scope this count depends on the included headers.
There a lambda needs a variable that owns it.

We permit more anonymous declarations than the Itanium ABI because we
are not free to ignore names with internal linkage (which matter for
verification). Fortunately, we don't need our anonymous indices to match
the numbers picked by the ABI (e.g., in its  nonterminals
<<discriminator>>, <<unnamed-type-name>>).

TODO: Clang does not use declaration contexts to separate names with
internal linkage inside function bodies. To assign disambiguating
anonymous indices, we have to traverse the function's body, and not just
the declaration context chain. See FunctionDecl::getBody and
Stmt::children.
*/

enum class ContextKind { Global, Scope, Ingorable };

static ContextKind classifyContext(const DeclContext &ctx,
                                   ClangPrinter &cprint) {
    if (false && cprint.trace(Trace::Name))
        cprint.trace("classifyContext", loc::of(ctx));

    switch (ctx.getDeclKind()) {
    case Decl::Kind::TranslationUnit:
        return ContextKind::Global;

    case Decl::Kind::Namespace:
    case Decl::Kind::Record:
    case Decl::Kind::CXXRecord:
    case Decl::Kind::ClassTemplateSpecialization:
    case Decl::Kind::ClassTemplatePartialSpecialization:
    case Decl::Kind::Function:
    case Decl::Kind::CXXMethod:
    case Decl::Kind::CXXConstructor:
    case Decl::Kind::CXXDestructor:
    case Decl::Kind::CXXConversion:
    case Decl::Kind::Block:
        return ContextKind::Scope;

    case Decl::Kind::Enum:
        /*
        technically, un-scoped enumerations are ignorable, but, for uniformity,
           we always use qualifiers on enumeration constants.
        return cast<EnumDecl>(ctx).isScoped() ? ContextKind::Scope :
                            ContextKind::Ingorable;
        */
        return ContextKind::Scope;

    case Decl::Kind::LinkageSpec:
    case Decl::Kind::ExternCContext:
    case Decl::Kind::Export:
    case Decl::Kind::RequiresExprBody:
    case Decl::Kind::CXXDeductionGuide:
        return ContextKind::Ingorable;

    default: {
        warning(cprint, loc::of(ctx)) << "ignoring declaration context\n";
        return ContextKind::Ingorable;
    }
    }
}

static bool isIgnorableContext(const DeclContext &ctx, ClangPrinter &cprint) {
    return classifyContext(ctx, cprint) == ContextKind::Ingorable;
}

static ref<const DeclContext> getNonIgnorableAncestor(const Decl &decl,
                                                      ClangPrinter &cprint) {
    auto fatal = [&](const std::string what, loc::loc loc) NORETURN {
        ::fatal(cprint, loc) << what << "\n";
        logging::die();
    };
    auto parent = [&](const DeclContext *ctx) {
        if (auto p = ctx->getParent()) {
            if (cprint.trace(Trace::Name))
                cprint.trace("getNonIgnorableAncestor skipping", loc::of(ctx));
            return p;
        } else
            fatal("declaration context outside any translation unit",
                  loc::of(ctx));
    };
    if (auto p = decl.getDeclContext()) {
        for (; isIgnorableContext(*p, cprint); p = parent(p))
            ;
        if (false && cprint.trace(Trace::Name)) {
            std::string what;
            llvm::raw_string_ostream os{what};
            os << "getNonIgnorableAncestor (= "
               << loc::describe(loc::of(p), cprint.getContext()) << ")";
            cprint.trace(what, loc::of(decl));
        }
        return ref{*p};
    } else
        fatal("declaration outside any translation unit\n", loc::of(decl));
}

// Decide if a declaration is named or anonymous.
static const NamedDecl *isNamed(const Decl &decl) {
    if (auto nd = dyn_cast<NamedDecl>(&decl))
        if (!nd->getIdentifier())
            return nullptr;
    if (auto nd = dyn_cast<NamespaceDecl>(&decl))
        return nd->isAnonymousNamespace() ? nullptr : nd;
    else if (auto crd = dyn_cast<CXXRecordDecl>(&decl)) {
        if (crd->isLambda() || crd->isAnonymousStructOrUnion())
            return nullptr;
        return crd;
    } else if (auto rd = dyn_cast<RecordDecl>(&decl))
        return rd->isAnonymousStructOrUnion() ? nullptr : rd;
    else if (auto ed = dyn_cast<EnumDecl>(&decl))
        // unnamed, scoped enums might be impossible
        return ed;
    else if (auto nd = dyn_cast<NamedDecl>(&decl))
        return nd;
    else
        return nullptr;
}

static bool isAnonymous(const Decl &decl) { return isNamed(decl) == nullptr; }

// Assign indices to anonymous declarations
static bool getAnonymousIndex(const DeclContext &ctx, const Decl &decl,
                              unsigned &acc, ClangPrinter &cprint) {
    for (auto d : ctx.decls()) {
        if (d == &decl)
            return true;
        if (!d) {
            fatal(cprint, loc::of(ctx))
                << "declaration context with null declaration\n";
            logging::die();
        }
        if (auto dctx = dyn_cast<DeclContext>(d)) {
            if (isIgnorableContext(*dctx, cprint) &&
                getAnonymousIndex(*dctx, decl, acc, cprint))
                return true;
        }
        if (isAnonymous(*d))
            ++acc;
    }
    return false;
}

// Reopened namespace fragments share one printed scope: return them in source
// order, so that names invented within that scope are assigned across all of
// them. Any other context is its own single fragment.
static llvm::SmallVector<const DeclContext *, 4>
getNamingFragments(const DeclContext &ctx) {
    llvm::SmallVector<const DeclContext *, 4> fragments;
    if (auto ns = dyn_cast<NamespaceDecl>(&ctx)) {
        for (auto fragment = ns->getMostRecentDecl(); fragment;
             fragment = fragment->getPreviousDecl())
            fragments.push_back(fragment);
        std::reverse(fragments.begin(), fragments.end());
    } else {
        fragments.push_back(&ctx);
    }
    return fragments;
}

// Unnamed tags without a typedef name use a declaration or a child.
struct InventedTagName {
    StringRef ctor;
    StringRef name;

    bool sameName(const InventedTagName &other) const {
        return ctor == other.ctor && name == other.name;
    }
};

static std::optional<InventedTagName> getInventedTagName(const TagDecl &decl) {
    if (!isAnonymous(decl) || decl.getTypedefNameForAnonDecl())
        return std::nullopt;

    // this heuristic tries to construct a name using the first declaration
    // that has that type. For example,
    //
    //  struct { } x;
    //
    // the name of the struct is essentially [decltype(x)].
    //
    // Only the declaration immediately following [decl] is considered.
    if (auto vd = dyn_cast_or_null<ValueDecl>(decl.getNextDeclInContext())) {
        auto type = vd->getType().getTypePtr();
        if (type->getAsTagDecl() == &decl && vd->getIdentifier())
            return InventedTagName{"Nfirst_decl",
                                   vd->getIdentifier()->getName()};
    }

    if (auto rd = dyn_cast<RecordDecl>(&decl)) {
        if (rd->getParent()->isTranslationUnit())
            return std::nullopt;
        for (auto i : rd->fields())
            if (i->getIdentifier())
                return InventedTagName{"Nfirst_child",
                                       i->getIdentifier()->getName()};
    } else if (auto ed = dyn_cast<EnumDecl>(&decl)) {
        for (auto i : ed->enumerators())
            if (i->getIdentifier())
                return InventedTagName{"Nfirst_child",
                                       i->getIdentifier()->getName()};
    }
    return std::nullopt;
}

// Stop at decl and set clash if an earlier tag has the same invented
// name. Sibling blocks share the function's declaration context.
static bool collidesWithEarlierTag(const DeclContext &ctx, const TagDecl &decl,
                                   const InventedTagName &name, bool &clash,
                                   ClangPrinter &cprint) {
    for (auto d : ctx.decls()) {
        if (d == &decl)
            return true;
        if (auto dctx = dyn_cast<DeclContext>(d))
            if (isIgnorableContext(*dctx, cprint) &&
                collidesWithEarlierTag(*dctx, decl, name, clash, cprint))
                return true;
        if (auto td = dyn_cast<TagDecl>(d))
            if (auto other = getInventedTagName(*td))
                if (other->sameName(name))
                    clash = true;
    }
    return false;
}

static bool collidesWithEarlierTag(const DeclContext &ctx, const TagDecl &decl,
                                   const InventedTagName &name,
                                   ClangPrinter &cprint) {
    bool clash = false;
    for (auto fragment : getNamingFragments(ctx))
        if (collidesWithEarlierTag(*fragment, decl, name, clash, cprint))
            return clash;
    return false;
}

static fmt::Formatter &printUnsupportedTemplateParam(CoqPrinter &print,
                                                     const NamedDecl *pdecl,
                                                     ClangPrinter &cprint,
                                                     loc::loc gloc,
                                                     const char *ctor,
                                                     StringRef msg) {
    auto loc = pdecl ? loc::refine(gloc, pdecl) : gloc;
    ::unsupported(cprint, loc) << msg << "\n";
    guard::ctor _(print, ctor, false);
    return print.str(msg);
}

} // namespace structured

// Use the canonical parameter list even when a definition renames
// the parameters of an enclosing class.
std::string ClangPrinter::templateParamName(unsigned depth, unsigned index,
                                            const NamedDecl *param) const {
    if (signatureDepth == depth)
        return std::to_string(index);

    for (auto d = decl_; d && d->getDeclContext();
         d = Decl::castFromDeclContext(d->getDeclContext())) {
        auto canon = d->getCanonicalDecl();
        const TemplateParameterList *ps = nullptr;
        auto td = recoverTemplate(*canon);
        if (td)
            ps = td->getTemplateParameters();
        else if (auto cd =
                     dyn_cast<ClassTemplatePartialSpecializationDecl>(canon))
            ps = cd->getTemplateParameters();
        else if (auto vd = dyn_cast<VarTemplatePartialSpecializationDecl>(canon))
            ps = vd->getTemplateParameters();
        if (ps && ps->size() > index && ps->getDepth() == depth) {
            // A member template keeps the names of its pattern, including
            // the depth used to name unnamed parameters.
            if (auto rt = dyn_cast_or_null<RedeclarableTemplateDecl>(td))
                if (auto orig = rt->getInstantiatedFromMemberTemplate()) {
                    ps = orig->getCanonicalDecl()->getTemplateParameters();
                    depth = ps->getDepth();
                }
            param = ps->getParam(index);
            break;
        }
    }
    if (param && param->getIdentifier())
        return param->getNameAsString();
    // Inner lists of template template parameters are relative to the
    // function template, independent of the depth of its enclosing class.
    if (signatureDepth && depth > *signatureDepth)
        depth -= *signatureDepth;
    auto prefix = "__type_";
    if (isa_and_nonnull<NonTypeTemplateParmDecl>(param))
        prefix = "__value_";
    else if (isa_and_nonnull<TemplateTemplateParmDecl>(param))
        prefix = "__template_";
    return (Twine(prefix) + Twine(depth) + "_" + Twine(index)).str();
}

std::string ClangPrinter::templateParamName(const NamedDecl &decl) const {
    auto name = [&](const auto &p) {
        return templateParamName(p.getDepth(), p.getIndex(), &p);
    };
    if (auto p = dyn_cast<TemplateTypeParmDecl>(&decl))
        return name(*p);
    if (auto p = dyn_cast<NonTypeTemplateParmDecl>(&decl))
        return name(*p);
    return name(cast<TemplateTemplateParmDecl>(decl));
}

namespace structured {

static fmt::Formatter &printTemplateParam(CoqPrinter &print,
                                          const NamedDecl *pdecl,
                                          ClangPrinter &cprint,
                                          loc::loc gloc) {
    if (ClangPrinter::debug && cprint.trace(Trace::Name))
        cprint.trace("printTemplateParam", loc::of(pdecl));

    if (!pdecl)
        return printUnsupportedTemplateParam(print, pdecl, cprint, gloc,
                                             "Punsupported",
                                             "null template parameter");

    always_assert(pdecl->isTemplateParameter() && "template parameter");
    auto &decl = *pdecl;

    if (decl.isParameterPack())
        return printUnsupportedTemplateParam(print, pdecl, cprint, gloc,
                                             "Punsupported",
                                             "template parameter pack");

    auto name = cprint.templateParamName(decl);

    switch (decl.getKind()) {
    case Decl::Kind::TemplateTypeParm: {
        guard::ctor _(print, "Ptype", false);
        return print.str(name);
    }

    case Decl::Kind::NonTypeTemplateParm: {
        auto &param = cast<NonTypeTemplateParmDecl>(decl);
        guard::ctor _(print, "Pvalue", false);
        print.str(name) << fmt::nbsp;
        return cprint.printQualType(print, param.getType(), loc::of(param));
    }

    case Decl::Kind::TemplateTemplateParm: {
        auto &param = cast<TemplateTemplateParmDecl>(decl);
        guard::ctor _(print, "Ptemplate", false);
        print.str(name) << fmt::nbsp;
        auto nested = cprint.withDecl(&param);
        return print.list(param.getTemplateParameters()->asArray(),
                          [&](const NamedDecl *p) {
                              printTemplateParam(print, p, nested, loc::of(p));
                          });
    }
    default:
        return printUnsupportedTemplateParam(print, pdecl, cprint, gloc,
                                             "Punsupported",
                                             "template parameter kind");
    }
}

static fmt::Formatter &printTemplateParamDefault(CoqPrinter &print,
                                                 const NamedDecl *pdecl,
                                                 ClangPrinter &cprint,
                                                 loc::loc gloc) {
    auto print_default = [&](const TemplateArgumentLoc &arg) -> auto & {
        guard::some _(print, false);
        return cprint.printTemplateArg(print, arg.getArgument(), loc::of(arg));
    };
#if CLANG_VERSION_MAJOR < 19
    auto print_default_type = [&](const QualType &type, loc::loc loc) -> auto & {
        guard::some _1(print, false);
        guard::ctor _2(print, "Atype", false);
        return cprint.printQualType(print, type, loc);
    };
    auto print_default_expr = [&](const Expr *expr) -> auto & {
        guard::some _1(print, false);
        guard::ctor _2(print, "Avalue", false);
        return cprint.printExpr(print, expr);
    };
#endif

    if (!pdecl)
        return print.none();

    switch (pdecl->getKind()) {
    case Decl::Kind::TemplateTypeParm: {
        auto &param = cast<TemplateTypeParmDecl>(*pdecl);
#if CLANG_VERSION_MAJOR < 19
        return param.hasDefaultArgument()
                   ? print_default_type(param.getDefaultArgument(),
                                        loc::of(param))
                   : print.none();
#else
        return param.hasDefaultArgument()
                   ? print_default(param.getDefaultArgument())
                   : print.none();
#endif
    }

    case Decl::Kind::NonTypeTemplateParm: {
        auto &param = cast<NonTypeTemplateParmDecl>(*pdecl);
#if CLANG_VERSION_MAJOR < 19
        return param.hasDefaultArgument()
                   ? print_default_expr(param.getDefaultArgument())
                   : print.none();
#else
        return param.hasDefaultArgument()
                   ? print_default(param.getDefaultArgument())
                   : print.none();
#endif
    }

    case Decl::Kind::TemplateTemplateParm: {
        auto &param = cast<TemplateTemplateParmDecl>(*pdecl);
        return param.hasDefaultArgument()
                   ? print_default(param.getDefaultArgument())
                   : print.none();
    }

    default:
        unsupported(cprint, gloc, false)
            << "template parameter default for kind "
            << pdecl->getDeclKindName() << "\n";
        return print.none();
    }
}

static fmt::Formatter &printTemplateParamEntry(CoqPrinter &print,
                                               const NamedDecl *param,
                                               ClangPrinter &cprint,
                                               loc::loc loc) {
    guard::tuple _(print);
    printTemplateParam(print, param, cprint, loc);
    print.next_tuple();
    return printTemplateParamDefault(print, param, cprint, loc);
}

static fmt::Formatter &printTemplateParamsForDecl(CoqPrinter &print,
                                                  const Decl &decl,
                                                  ClangPrinter &cprint) {
    if (ClangPrinter::debug && cprint.trace(Trace::Name))
        cprint.trace("printTemplateParamsForDecl", loc::of(decl));
    ParameterLists lists;
    if (collectParameterLists(decl, cprint.getContext(), lists)) {
        guard::list _(print);
        for (auto [params, loc] : lists)
            for (auto param : params->asArray())
                printTemplateParamEntry(print, param, cprint, loc) << fmt::cons;
        return print.output();
    } else
        return print.output() << "nil";
}

static fmt::Formatter &printTemplateArg(CoqPrinter &print,
                                        const NamedDecl *pdecl,
                                        ClangPrinter &cprint,
                                        loc::loc gloc) {
    if (ClangPrinter::debug && cprint.trace(Trace::Name))
        cprint.trace("printTemplateArg", loc::of(pdecl));

    if (!pdecl)
        return printUnsupportedTemplateParam(print, pdecl, cprint, gloc,
                                             "Aunsupported",
                                             "null template parameter");

    always_assert(pdecl->isTemplateParameter() && "template parameter");
    auto &decl = *pdecl;

    auto name = cprint.templateParamName(decl);

    switch (decl.getKind()) {
    case Decl::Kind::TemplateTypeParm: {
        guard::ctor _1(print, "Atype", false);
        guard::ctor _2(print, "Tparam", false);
        return print.str(name);
    }

    case Decl::Kind::NonTypeTemplateParm: {
        guard::ctor _1(print, "Avalue", false);
        guard::ctor _2(print, "Eparam", false);
        return print.str(name);
    }

    case Decl::Kind::TemplateTemplateParm: {
        guard::ctor _(print, "Atemplate_param", false);
        return print.str(name);
    }

    default:
        return printUnsupportedTemplateParam(print, pdecl, cprint, gloc,
                                             "Aunsupported",
                                             "template parameter kind");
    }
}

static fmt::Formatter &printTemplateArg(CoqPrinter &print,
                                        const TemplateArgument &arg,
                                        ClangPrinter &cprint,
                                        loc::loc loc) {
    if (ClangPrinter::debug && cprint.trace(Trace::Name))
        cprint.trace("printTemplateArg", loc);
    auto kind = arg.getKind();
    auto Avalue = [&](auto val) -> auto & {
        guard::ctor _(print, "Avalue", false);
        val();
        return print.output();
    };
    switch (kind) {
    case TemplateArgument::ArgKind::Type: {
        guard::ctor _(print, "Atype", false);
        return cprint.printQualType(print, arg.getAsType(), loc);
    }
    case TemplateArgument::ArgKind::Expression:
        return Avalue(
            [&]() { return cprint.printExpr(print, arg.getAsExpr()); });

    case TemplateArgument::ArgKind::Integral:
        return Avalue([&]() {
            guard::ctor _(print, "Eint", false);
            print.output() << arg.getAsIntegral() << fmt::nbsp;
            return cprint.printQualType(print, arg.getIntegralType(), loc);
        });

    case TemplateArgument::ArgKind::NullPtr:
        return Avalue([&]() -> auto & {
            auto t = arg.getNullPtrType();
            if (t->isNullPtrType())
                return print.output() << "Enull";
            guard::ctor cast(print, "Ecast", false);
            auto kind = t->isMemberPointerType() ? "Cnull2memberptr" : "Cnull2ptr";
            print.ctor(kind, false);
            cprint.printQualType(print, t, loc);
            return print.end_ctor() << fmt::nbsp << "Enull";
        });

    case TemplateArgument::ArgKind::Declaration:
        return Avalue([&]() -> auto & {
            auto decl = arg.getAsDecl();
            auto t = arg.getParamTypeForDecl();
            if (isa<TemplateParamObjectDecl>(decl) ||
                cprint.getContext().hasSameType(t->getPointeeType(),
                                                decl->getType())) {
                // Only a function signature records a reference parameter.
                if (t->isReferenceType() && !cprint.getFunction())
                    print.lossy = true;
                return cprint.printValueDeclExpr(print, decl);
            }
            guard::ctor cast(print, "Ecast", false);
            print.ctor("Cnoop", false);
            cprint.printQualType(print, t, loc);
            print.end_ctor() << fmt::nbsp;
            return cprint.printValueDeclExpr(print, decl);
        });

    case TemplateArgument::ArgKind::Pack: {
        guard::ctor _(print, "Apack", false);
        return print.list(arg.getPackAsArray(), [&](auto value) {
            printTemplateArg(print, value, cprint, loc);
        });
    }
    case TemplateArgument::ArgKind::Template: {
        auto templ = arg.getAsTemplate();
        if (auto dt = templ.getAsTemplateDecl()) {
            if (auto ttp = dyn_cast<TemplateTemplateParmDecl>(dt)) {
                return printTemplateArg(print, ttp, cprint, loc);
            }
            guard::ctor _(print, "Atemplate", false);
            return cprint.printName(print, *dt);
        } /* else if (auto qtn = templ.getAsQualifiedTemplateName()) {
          return cprint.printName(print, qtn->getQualifier(), qtn->get)
        } */
        [[fallthrough]];
    }
    default: {
        auto k = templateArgumentKindName(kind);
        if (cprint.warn_well_known) {
            unsupported(cprint, loc, false)
                << "template argument of kind " << k << "\n";
#if 19 <= CLANG_VERSION_MAJOR
            arg.dump();
#else
            arg.dump(logging::debug());
#endif
        }
        guard::ctor _(print, "Aunsupported", false);
        return print.str(k);
    }
    }
}

static fmt::Formatter &
printTemplateArgList(CoqPrinter &print, const TemplateArgumentList &args,
                     ClangPrinter &cprint, loc::loc loc) {
    if (ClangPrinter::debug && cprint.trace(Trace::Name))
        cprint.trace("printTemplateArgList", loc);
    return print.list(args.asArray(), [&](auto &arg) {
        printTemplateArg(print, arg, cprint, loc);
    });
}

static const TemplateArgumentList *recoverTemplateArgs(const Decl &decl) {
    if (auto d = dyn_cast<ClassTemplateSpecializationDecl>(&decl))
        return &d->getTemplateInstantiationArgs();
    if (auto d = dyn_cast<VarTemplateSpecializationDecl>(&decl))
        return &d->getTemplateInstantiationArgs();
    if (auto d = dyn_cast<FunctionDecl>(&decl))
        return d->getTemplateSpecializationArgs();
    return nullptr;
}

using ArgumentLists =
    SmallVector<std::pair<const TemplateArgumentList *, loc::loc>>;

// Returns the total length of lists appended to dest
static unsigned collectArgumentLists(const Decl &decl,
                                     const ASTContext &context,
                                     ArgumentLists &dest) {
    auto n = 0;
    if (auto ctx = decl.getDeclContext()) {
        auto loc = loc::of(decl);
        auto &cdecl = cast<const Decl>(*ctx);
        n += collectArgumentLists(cdecl, context, dest);
        if (auto args = recoverTemplateArgs(decl)) {
            n += args->size();
            dest.push_back(std::make_pair(args, loc));
        }
    }
    return n;
}

static fmt::Formatter &printTemplateArgsForDecl(CoqPrinter &print,
                                                const Decl &decl,
                                                ClangPrinter &cprint) {
    if (ClangPrinter::debug && cprint.trace(Trace::Name))
        cprint.trace("printTemplateArgsForDecl", loc::of(decl));
    ArgumentLists lists;
    if (collectArgumentLists(decl, cprint.getContext(), lists)) {
        guard::list _(print);
        for (auto [args, loc] : lists)
            for (auto arg : args->asArray())
                printTemplateArg(print, arg, cprint, loc) << fmt::cons;
        return print.output();
    } else
        return print.output() << "nil";
}

static fmt::Formatter &printFunctionQualifiers(CoqPrinter &print,
                                               const FunctionDecl &decl,
                                               ClangPrinter &cprint) {
    if (ClangPrinter::debug && cprint.trace(Trace::Name))
        cprint.trace("printFunctionQualifiers", loc::of(decl));
    const char *const_volatile_cat[2][2][3] = {
        {{"N", "Nl", "Nr"}, {"Nv", "Nvl", "Nvr"}},
        {{"Nc", "Ncl", "Ncr"}, {"Ncv", "Ncvl", "Ncvr"}}};

    if (auto md = dyn_cast<CXXMethodDecl>(&decl)) {
        static_assert(RefQualifierKind::RQ_None == 0);
        static_assert(RefQualifierKind::RQ_LValue == 1);
        static_assert(RefQualifierKind::RQ_RValue == 2);
        return print.output()
               << "function_qualifiers."
               << const_volatile_cat[md->isConst()][md->isVolatile()]
                                    [md->getRefQualifier()];
    } else {
        return print.output() << "function_qualifiers.N";
    }

    return print.output();
}

static fmt::Formatter &printDeclarationName(CoqPrinter &print,
                                             DeclarationName name,
                                             ClangPrinter &cprint) {
    switch (name.getNameKind()) {
    case DeclarationName::Identifier: {
        guard::ctor _(print, "Nid", false);
        return print.str(name.getAsString());
    }
    case DeclarationName::CXXConstructorName:
        return print.output() << "Nctor";
    case DeclarationName::CXXDestructorName:
        return print.output() << "Ndtor";
    case DeclarationName::CXXOperatorName: {
        guard::ctor _(print, "Nop", false);
        return cprint.printOverloadableOperator(
            print, name.getCXXOverloadedOperator(), loc::none);
    }
    case DeclarationName::CXXConversionFunctionName:
        return print.output() << "Nop_conv";
    case DeclarationName::CXXLiteralOperatorName: {
        guard::ctor _(print, "Nop_lit", false);
        return print.str(name.getCXXLiteralIdentifier()->getName());
    }
    default:
        print.lossy = true;
        return print.output() << "(Nunsupported_atomic \"printDeclarationName("
                              << name.getNameKind() << ")\")";
    }
}

static void printKinds(CoqPrinter &print, const TemplateParameterList &ps,
                       ClangPrinter &cprint) {
    print.list(ps.asArray(), [&](const NamedDecl *p) {
        if (p->isParameterPack())
            print.ctor("Kpack", false);
        if (auto v = dyn_cast<NonTypeTemplateParmDecl>(p)) {
            print.lossy |= v->isExpandedParameterPack();
            guard::ctor _(print, "Kvalue", false);
            cprint.printQualType(print, v->getType(), loc::of(v));
        } else if (auto t = dyn_cast<TemplateTemplateParmDecl>(p)) {
            print.lossy |= t->isExpandedParameterPack();
            guard::ctor _(print, "Ktemplate", false);
            printKinds(print, *t->getTemplateParameters(), cprint);
        } else
            print.output() << "Ktype";
        if (p->isParameterPack())
            print.end_ctor();
    });
}

static fmt::Formatter &printAtomicName(const DeclContext &ctx, const Decl &decl,
                                       CoqPrinter &print,
                                       ClangPrinter &cprint) {
    if (ClangPrinter::debug && cprint.trace(Trace::Name))
        cprint.trace("printAtomicName", loc::of(decl));

    std::optional<guard::ctor> mark;
    auto markUnit = [&] {
        mark.emplace(print, "Nstatic", false);
        print.str(ClangPrinter::unitId) << fmt::nbsp;
    };
    // Mark the outermost component with internal linkage.
    if (!ClangPrinter::unitId.empty() && ctx.isFileContext()) {
        auto parent = dyn_cast<NamespaceDecl>(&ctx);
        auto ns = dyn_cast<NamespaceDecl>(&decl);
        if ((!parent || (!parent->isAnonymousNamespace() &&
                         !parent->isInAnonymousNamespace())) &&
            (ns ? ns->isAnonymousNamespace()
                : isa<FunctionDecl, VarDecl>(decl) &&
                      cast<NamedDecl>(decl).getFormalLinkage() == Linkage::Internal)) {
            markUnit();
        }
    }

    auto unsupported = [&](StringRef what) -> auto & {
        ::unsupported(cprint, loc::of(decl)) << what << "\n";
        print.lossy = true;
        guard::ctor ctor(print, "Nunsupported_atomic", false);
        return print.str(what);
    };

    // finds the duplicate index for a name. For example, the clang AST
    // sometimes ends up with multiple variables with the same name, e.g. due to
    // template parameter pack expansion. This logic aims to find which index we
    // want.
    auto duplicate_index = [&](const NamedDecl &nd) -> int {
        if (auto dc = decl.getParentFunctionOrMethod()) {
            auto body = dyn_cast<FunctionDecl>(dc)->getBody();
            // Count each entity at its first declaration.
            struct Finder : RecursiveASTVisitor<Finder> {
                unsigned count{0};
                int result{-1};
                const Decl *const target;
                const std::string target_name;
                Finder(const NamedDecl *_target)
                    : target(_target->getCanonicalDecl()),
                      target_name(_target->getNameAsString()) {
                }
                bool shouldVisitLambdaBody() const { return false; }
                bool VisitDecl(Decl *d) {
                    if (!d->isCanonicalDecl())
                        return true;
                    if (d == target) {
                        result = count;
                        return false; // stop traversal
                    } else if (auto nd2 = dyn_cast<NamedDecl>(d)) {
                        if (target_name == nd2->getNameAsString())
                            ++count;
                    }
                    return true;
                }
            } finder{&nd};
            finder.TraverseStmt(body);
            if (finder.result < 0) {
                // TODO: figure out what is wrong in the above code that we
                // can see a reference to a name that is not in scope.
                logging::verbose() << "Failed to find target "
                                   << nd.getNameAsString() << " in ";
                body->dump(logging::verbose(), ctx.getParentASTContext());
            }
            return finder.result;
        }
        return 0;
    };

    auto ident_of = [&](const NamedDecl &nd) -> auto & {
        auto n = duplicate_index(nd);
        if (n == -1) {
            return unsupported("failed to find identifier");
        } else {
            guard::ctor _(print, "Nid", false);
            if (n) {
                auto t = nd.getNameAsString();
                t += "'" + std::to_string(n - 1);
                return print.str(t);
            } else {
                return print.str(nd.getName());
            }
        }
    };

    auto ident = [&]() -> auto & {
        if (auto nd = isNamed(decl))
            return ident_of(*nd);
        always_assert(false && "ident for un-named term");
        return unsupported("ident for un-named term");
    };

    auto anonymous = [&]() -> auto & {
        // An index in a namespace depends on the other included headers.
        if (ctx.isFileContext())
            markUnit();
        guard::ctor _(print, "Nanon", false);
        unsigned i = 0;
        for (auto fragment : getNamingFragments(ctx))
            if (getAnonymousIndex(*fragment, decl, i, cprint))
                return print.output() << i;
        // An instantiated default argument can be absent from the context.
        print.lossy = true;
        return print.output() << i;
    };

    auto ident_or_anon = [&](const std::optional<std::string> anon_error =
                                 std::nullopt) -> auto & {
        if (isNamed(decl)) {
            return ident();
        } else if (!anon_error) {
            return anonymous();
        } else
            return unsupported(anon_error.value());
    };
    if (auto td = dyn_cast<TagDecl>(&decl)) {
        if (isNamed(*td)) {
            return ident();
        }
        if (auto type_def = td->getTypedefNameForAnonDecl()) {
            // Agree with the name printed for [type_def] itself, including its
            // discriminator among same-named local declarations.
            return ident_of(*type_def);
        }
        if (auto invented = getInventedTagName(*td)) {
            // Only the first tag with this name keeps it.
            if (collidesWithEarlierTag(ctx, *td, *invented, cprint))
                return anonymous();
            guard::ctor _(print, invented->ctor, false);
            return print.str(invented->name);
        }
    } else if (auto ns = dyn_cast<NamespaceDecl>(&decl)) {
        if (isNamed(*ns)) {
            return ident();
        }
        return print.output() << "Nanonymous";
        /*
        for (auto i : ns->decls()) {
          if (auto nd = dyn_cast<NamedDecl>(i)) {
            if (nd->getIdentifier()) {
              guard::ctor _(print, "Nnamespace_by_decl", false);
              return print.str(nd->getIdentifier()->getName());
            }
          }
        } */
    }

    switch (decl.getKind()) {
    case Decl::Kind::Namespace:
    case Decl::Kind::NamespaceAlias:
    case Decl::Kind::Record:
    case Decl::Kind::CXXRecord:
    case Decl::Kind::Enum:
    case Decl::Kind::TypeAlias:
    case Decl::Kind::Typedef:
    case Decl::Kind::ClassTemplate:
        return ident_or_anon();

    case Decl::Kind::Field:
        /*
        TODO: Other parts of cpp2v emit anonymous fields using
        <<field_name.t>>. Here, we use <<Nanon>>.
        */
        return ident_or_anon();

    case Decl::Kind::FunctionTemplate:
    case Decl::Kind::Function:
    case Decl::Kind::CXXMethod:
    case Decl::Kind::CXXConstructor:
    case Decl::Kind::CXXDestructor:
    case Decl::Kind::CXXConversion:
        return printDeclarationName(print, recoverFunction(decl)->getDeclName(),
                                    cprint);

    case Decl::Kind::TypeAliasTemplate:
    case Decl::Kind::VarTemplate:
    case Decl::Kind::VarTemplateSpecialization:
    case Decl::Kind::VarTemplatePartialSpecialization:
        return ident_or_anon("anonymous template");

    case Decl::Kind::Var:
        return ident_or_anon("anonymous variable");

    case Decl::Kind::EnumConstant:
        /*
        Enum constant names should not arise in practice (see
        `Eenum_const`). They're supported here for `--test-name`.

        Enumerators are always scoped by their (unique) enumeration name, and
        are unique within it, so they get no discriminator: references print
        `Eenum_const <enum> <identifier>` and must find the same name.
        */
        if (auto nd = isNamed(decl)) {
            guard::ctor _(print, "Nid", false);
            return print.str(nd->getName());
        }
        return unsupported("anonymous enum constant");
        // TODO: Ndecltype
    case Decl::Kind::Binding:
        return ident_or_anon("anonymous binding");
    default:
        std::string what;
        llvm::raw_string_ostream os{what};
        os << "atomic name of kind " << decl.getDeclKindName();
        return unsupported(what);
    }
}

// Clang records the owner of an inline or templated initializer. For an
// ordinary variable, find the closure in the initializer and count there.
static std::pair<const VarDecl *, unsigned>
lambdaVariable(const CXXRecordDecl &rd, const DeclContext &ctx) {
    if (auto owner = rd.getLambdaContextDecl()) {
        if (auto v = dyn_cast<VarDecl>(owner); v && v->isFileVarDecl())
            return {v, rd.getLambdaIndexInContext()};
    } else if (ctx.isFileContext() || ctx.isRecord()) {
        for (auto d : rd.getDeclContext()->decls()) {
            auto v = dyn_cast<VarDecl>(d);
            if (!v || !v->isFileVarDecl())
                continue;
            unsigned index = 0;
            auto find = [&](auto &self, const Stmt *s) -> bool {
                if (!s)
                    return false;
                if (auto l = dyn_cast<LambdaExpr>(s)) {
                    if (l->getLambdaClass() == &rd)
                        return true;
                    if (l->getLambdaClass()->getDeclContext() ==
                        rd.getDeclContext())
                        ++index;
                }
                for (auto child : s->children())
                    if (self(self, child))
                        return true;
                return false;
            };
            if (find(find, v->getAnyInitializer()))
                return {v, index};
        }
    }
    return {};
}

static void printScopedName(CoqPrinter &print, const Decl &decl,
                            ClangPrinter &cprint) {
    auto ctx = getNonIgnorableAncestor(decl, cprint);
    if (auto rd = dyn_cast<CXXRecordDecl>(&decl); rd && rd->isLambda()) {
        if (auto [v, i] = lambdaVariable(*rd, ctx); v) {
            for (auto d : v->getDeclContext()->lookup(v->getDeclName()))
                if (isa<TagDecl>(d))
                    print.lossy = true;
            guard::ctor scoped(print, "Nscoped", false);
            cprint.printName(print, *v) << fmt::nbsp;
            guard::ctor anon(print, "Nanon", false);
            print.output() << i;
            return;
        }
    }
    bool global = ctx->isTranslationUnit() ||
                  (isa<FunctionDecl>(decl) && cast<FunctionDecl>(decl).isExternC()) ||
                  (isa<VarDecl>(decl) && cast<VarDecl>(decl).isExternC());
    guard::ctor _(print, global ? "Nglobal" : "Nscoped", false);
    if (!global) {
        const Decl &scope = toDecl(ctx, cprint, loc::of(decl));
        if (auto fd = dyn_cast<FunctionDecl>(&scope); fd && fd->isExternC()) {
            guard::ctor fn(print, "core.Nfunction", false);
            cprint.printName(print, scope) << " signature.c";
        } else
            cprint.printName(print, scope);
        print.output() << fmt::nbsp;
    }
    printAtomicName(ctx, decl, print, cprint);
}

// Non-template methods need a key only when constraints distinguish
// overloads with the same signature. Check even unsatisfied constraints.
static bool hasTwin(const CXXMethodDecl &decl) {
    auto &ctx = decl.getASTContext();
    auto canon = decl.getCanonicalDecl();
    bool constrained = bool(decl.getTrailingRequiresClause());
    for (auto d : decl.getParent()->decls()) {
        auto m = dyn_cast<CXXMethodDecl>(d);
        if (not m or m->getPrimaryTemplate() or m->getCanonicalDecl() == canon or
            m->getDeclName() != decl.getDeclName() or
            m->param_size() != decl.param_size() or
            m->isVariadic() != decl.isVariadic() or
            m->getMethodQualifiers() != decl.getMethodQualifiers() or
            m->getRefQualifier() != decl.getRefQualifier())
            continue;
        if (not constrained and not m->getTrailingRequiresClause())
            continue;
        // Compare canonical parameter types: like BRiCk names, they drop
        // top-level qualifiers and adjust arrays and functions to pointers.
        bool same = true;
        for (unsigned i = 0; i < m->param_size(); ++i)
            same = same and
                   ctx.getCanonicalParamType(m->getParamDecl(i)->getType()) ==
                       ctx.getCanonicalParamType(
                           decl.getParamDecl(i)->getType());
        if (same)
            return true;
    }
    return false;
}

static void printFunctionName(CoqPrinter &print, const FunctionDecl &decl,
                              ClangPrinter &cprint) {
    // The primary template of a member specialization already contains
    // the arguments of the enclosing class.
    auto ft = decl.getPrimaryTemplate();
    if (!ft)
        ft = decl.getDescribedFunctionTemplate();
    const auto &fd = *(ft ? ft->getTemplatedDecl() : &decl)->getCanonicalDecl();
    auto cv = dyn_cast<CXXConversionDecl>(&fd);
    auto sig = cprint.withDecl(&fd);
    auto ps = ft ? ft->getCanonicalDecl()->getTemplateParameters() : nullptr;
    if (ps) {
        sig.signatureDepth = ps->getDepth();
        if (ps->hasAssociatedConstraints() || fd.getTrailingRequiresClause())
            print.lossy = true;
    } else if (auto md = dyn_cast<CXXMethodDecl>(&fd); md && hasTwin(*md))
        // The destructor that the class selects has the usual name.
        print.lossy = md->isDependentContext() || !isa<CXXDestructorDecl>(md) ||
                      md->isIneligibleOrNotSelected();

    if (fd.isMemberLikeConstrainedFriend() || fd.hasAttr<EnableIfAttr>() ||
        fd.getType()->castAs<FunctionType>()->getCallConv() == CC_X86RegCall ||
        llvm::any_of(fd.parameters(), [](const ParmVarDecl *p) {
            return p->isExplicitObjectParameter() ||
                   p->hasAttr<PassObjectSizeAttr>();
        }))
        print.lossy = true;

    if (fd.isExternC() || isa<CXXDestructorDecl>(fd))
        return printScopedName(print, decl, cprint);

    guard::ctor _(print, ps ? "Ntemplate_fn" : cv ? "Nconversion" : "Nfunction",
                  false);
    printScopedName(print, decl, cprint);
    print.output() << fmt::nbsp;
    printFunctionQualifiers(print, fd, sig) << fmt::nbsp;
    auto printReturn = [&] {
        sig.printQualType(print, fd.getDeclaredReturnType(), loc::of(fd));
    };
    if (cv && !ps)
        return printReturn();

    sig.printVariadic(print, fd.isVariadic()) << fmt::nbsp;
    print.list(fd.parameters(), [&](auto *p) {
        sig.printQualType(print, p->getType().getUnqualifiedType(), loc::of(p));
    });
    if (!ps)
        return;

    print.output() << fmt::nbsp;
    if (isa<CXXConstructorDecl>(fd))
        print.none();
    else {
        guard::some some(print, false);
        printReturn();
    }
    print.output() << fmt::nbsp;
    printKinds(print, *ps, sig);
}

static void printName(CoqPrinter &print, const NamedDecl &decl,
                      ClangPrinter &cprint) {
    // A template used as a template argument has no arguments of its own.
    auto td = isa<TemplateDecl>(decl) && !isa<FunctionTemplateDecl>(decl)
                  ? nullptr
                  : recoverTemplate(decl);
    auto sd = recoverSpecialization(decl);
    if (td || sd)
        print.ctor("Ninst", false);
    if (auto fd = recoverFunction(decl)) {
        if (print.definitions && fd->getPrimaryTemplate()) {
            auto [term, lossy] = print.render([&](CoqPrinter &inner) {
                printFunctionName(inner, *fd, cprint);
            });
            print.lossy |= lossy;
            print.signature(term);
        } else
            printFunctionName(print, *fd, cprint);
    } else
        printScopedName(print, decl, cprint);
    if (td || sd) {
        print.output() << fmt::nbsp;
        if (td)
            print.list(td->getTemplateParameters()->asArray(),
                       [&](const NamedDecl *p) {
                           printTemplateArg(print, p, cprint, loc::of(p));
                       });
        else
            printTemplateArgList(print, sd->args, cprint, loc::of(decl));
        print.end_ctor();
    }
}

static fmt::Formatter &printDtorName(CoqPrinter &print,
                                     const CXXRecordDecl &decl,
                                     ClangPrinter &cprint) {
    if (ClangPrinter::debug && cprint.trace(Trace::Name))
        cprint.trace("printDtorName", loc::of(decl));

    if (!decl.isDependentContext() && decl.hasDefinition())
        if (auto dtor = decl.getDestructor())
            return cprint.printName(print, *dtor);
    guard::ctor _(print, "Nscoped", false);
    cprint.printName(print, decl) << fmt::nbsp;
    return print.output() << "Ndtor";
}

} // namespace structured

template <typename T>
T &deref(CoqPrinter &print, ClangPrinter &cprint, const std::string whence,
         T *p, loc::loc loc) {
    if (!p) {
        fatal(cprint, loc) << whence << ": null pointer\n";
        print.die();
    }
    return *p;
}

fmt::Formatter &ClangPrinter::printNameComment(CoqPrinter &print,
                                               const Decl &decl) {
    if (trace(Trace::Name))
        trace("printNameComment", loc::of(decl));
    if (comment_)
        if (auto nd = dyn_cast<NamedDecl>(&decl)) {
            std::string cmt;
            llvm::raw_string_ostream os{cmt};
            structured::printNameForDiagnostics(os, *nd, getContext());
            return print.cmt(cmt);
        }
    return print.output();
}

fmt::Formatter &ClangPrinter::printNameAsKey(CoqPrinter &print,
                                             const Decl &decl) {
    if (trace(Trace::Name))
        trace("printNameAsKey", loc::of(decl));
    return printName(print, decl);
}

fmt::Formatter &ClangPrinter::printNameAsKey(CoqPrinter &print, const Decl *p,
                                             loc::loc loc) {
    return printNameAsKey(print, deref(print, *this, "printNameAsKey", p, loc));
}

fmt::Formatter &ClangPrinter::printName(CoqPrinter &print, const Decl &decl,
                                        bool full) {
    if (trace(Trace::Name))
        trace("printName", loc::of(decl));
    auto temp = withDecl(&decl);
    temp.inName = true;
    if (!full)
        return structured::printAtomicName(*decl.getDeclContext(), decl, print,
                                           temp);

    const auto &nd = cast<NamedDecl>(decl);
    if (print.reference(&nd))
        return print.output();

    if (isa<ParmVarDecl>(decl) ||
        !isa<FunctionDecl, FunctionTemplateDecl, VarDecl, TagDecl>(decl)) {
        structured::printName(print, nd, temp);
        return print.output();
    }

    auto [name, lossy] = print.render([&](CoqPrinter &inner) {
        structured::printName(inner, nd, temp);
    });
    if (!lossy)
        return print.output() << name;

    std::string key;
    if (decl.isTemplated() || isa<FunctionTemplateDecl>(decl)) {
        // A pattern has no link name. Include its constraints but omit the body.
        auto policy = getContext().getPrintingPolicy();
        policy.TerseOutput = true;
        llvm::raw_string_ostream out(key);
        auto td = recoverTemplate(decl);
        (td ? td->getCanonicalDecl() : decl.getCanonicalDecl())->print(out, policy);
    } else {
        bool mangled;
        std::tie(key, mangled) = linkName(nd);
        if (!mangled)
            return print.output() << name;
    }
    guard::ctor _(print, "Nkeyed", false);
    print.output() << name << fmt::nbsp;
    return print.str(key);
}

fmt::Formatter &ClangPrinter::printName(CoqPrinter &print, const Decl *p,
                                        loc::loc loc, bool full) {
    return printName(print, deref(print, *this, "printName", p, loc), full);
}

fmt::Formatter &ClangPrinter::printDtorName(CoqPrinter &print,
                                            const CXXRecordDecl &decl) {
    if (trace(Trace::Name))
        trace("printDtorName", loc::of(decl));
    return structured::printDtorName(print, decl, *this);
}

fmt::Formatter &ClangPrinter::printUnqualifiedName(CoqPrinter &print,
                                                   const NamedDecl &decl) {
    if (trace(Trace::Name))
        trace("printUnqualifiedName", loc::of(decl));
    if (auto id = decl.getIdentifier())
        return print.str(id->getName());
    else {
        unsupported(*this, loc::of(decl)) << "unnamed, unqualified name\n";
        return print.str("<unsupported unnamed, unqualified name>");
    }
}

fmt::Formatter &ClangPrinter::printUnqualifiedName(CoqPrinter &print,
                                                   const NamedDecl *p,
                                                   loc::loc loc) {
    return printUnqualifiedName(
        print, deref(print, *this, "printUnqualifiedName", p, loc));
}

fmt::Formatter &ClangPrinter::printTemplateParamsForDecl(CoqPrinter &print,
                                                         const Decl &decl) {
    if (trace(Trace::Name))
        trace("printTemplateParamsForDecl", loc::of(decl));
    return structured::printTemplateParamsForDecl(print, decl, *this);
}

fmt::Formatter &ClangPrinter::printTemplateArg(CoqPrinter &print,
                                               const TemplateArgument &arg,
                                               loc::loc loc) {
    if (trace(Trace::Name))
        trace("printTemplateArg", loc);
    return structured::printTemplateArg(print, arg, *this, loc);
}

fmt::Formatter &
ClangPrinter::printTemplateArgs(CoqPrinter &print,
                                ArrayRef<TemplateArgument> args) {
    if (trace(Trace::Name))
        trace("printTemplateArgs", loc::none);
    auto &cprint = *this;
    return print.list(args, [&](auto &arg) {
        structured::printTemplateArg(print, arg, cprint, loc::none);
    });
}

fmt::Formatter &
ClangPrinter::printTemplateArgs(CoqPrinter &print,
                                ArrayRef<TemplateArgumentLoc> args) {
    if (trace(Trace::Name))
        trace("printTemplateArgs", loc::none);
    auto &cprint = *this;
    return print.list(args, [&](auto &arg) {
        structured::printTemplateArg(print, arg.getArgument(), cprint,
                                     loc::of(arg));
    });
}

fmt::Formatter &ClangPrinter::printTemplateArgsForDecl(CoqPrinter &print,
                                                       const Decl &decl) {
    if (trace(Trace::Name))
        trace("printTemplateArgsForDecl", loc::of(decl));
    return structured::printTemplateArgsForDecl(print, decl, *this);
}

fmt::Formatter &ClangPrinter::printNestedName(CoqPrinter &print,
                                              NestedNameSpecifierArg spec,
                                              loc::loc loc) {
#if CLANG_VERSION_MAJOR >= 22
    if (!spec) {
        unsupported(*this, loc, true) << "empty NestedNameSpecifier\n";
        guard::ctor _{print, "Nunsupported", false};
        print.output() << "\"NestedNameSpecifier(empty)\"";
        return print.output();
    }

    switch (spec.getKind()) {
    case NestedNameSpecifier::Kind::Null:
        llvm_unreachable("unexpected Null NestedNameSpecifier");
    case NestedNameSpecifier::Kind::Global:
        // global itself is un-representable, so all callers of this function
        // guarantee this
        llvm_unreachable("unspected Global NestedNameSpecifier");
    case NestedNameSpecifier::Kind::Namespace: {
        NamespaceAndPrefix np = spec.getAsNamespaceAndPrefix();
        if (np.Prefix &&
            np.Prefix.getKind() != NestedNameSpecifier::Kind::Global) {
            guard::ctor _{print, "Nscoped"};
            printNestedName(print, np.Prefix, loc) << fmt::nbsp;
            printName(print, np.Namespace, loc, false);

        } else {
            printName(print, np.Namespace, loc);
        }
        break;
    }
    case NestedNameSpecifier::Kind::Type: {
        guard::ctor _{print, "Ndependent", false};
        printType(print, spec.getAsType(), loc);
        break;
    }
    case NestedNameSpecifier::Kind::MicrosoftSuper: {
        unsupported(*this, loc, true)
            << "unsupported NestedNameSpecifier MicrosoftSuper\n";
        guard::ctor _{print, "Nunsupported", false};
        print.output() << "\"NestedNameSpecifier(MicrosoftSuper)\"";
        break;
    }
    }
    return print.output();
#else
    if (auto ns = spec->getAsNamespace()) {
        printName(print, ns, loc);
    } else if (auto nsa = spec->getAsNamespaceAlias()) {
        printName(print, nsa, loc);
    } else if (auto type = spec->getAsType()) {
        guard::ctor _(print, "Ndependent", false);
        printType(print, type, loc);
    } else if (auto id = spec->getAsIdentifier()) {
        bool is_global = not spec->getPrefix() ||
                         spec->getPrefix()->getKind() ==
                             NestedNameSpecifier::SpecifierKind::Global;

        guard::ctor _(print, is_global ? "Nglobal" : "Nscoped", false);
        if (not is_global) {
            printNestedName(print, spec->getPrefix(), loc) << fmt::nbsp;
        }
        // TODO: this is incorrect. i need to print an atomic name, possibly
        // with specializations.
        guard::ctor __(print, "Nid", false);
        print.str(id->getName());
    } else {
        unsupported(*this, loc, true)
            << "unsupported NestedNameSpecifier " << spec->getKind() << "\n";
        guard::ctor _{print, "Nunsupported", false};
        print.output() << "\"NestedNameSpecifier(" << spec->getKind() << ")\"";
    }
    return print.output();
#endif
}

fmt::Formatter &ClangPrinter::printUnresolvedName(CoqPrinter &print,
                                                  NestedNameSpecifierArg nn,
                                                  const DeclarationName &name,
                                                  loc::loc loc) {

    if (not nn) {
        // There is no prefix. Incomplete!
        guard::ctor _(print, "Nlocal", false);
        return structured::printDeclarationName(print, name, *this);
#if CLANG_VERSION_MAJOR >= 22
    } else if (nn.getKind() == NestedNameSpecifier::Kind::Global) {
#else
    } else if (nn->getKind() == NestedNameSpecifier::Global) {
#endif
        guard::ctor _(print, "Nglobal", false);
        return structured::printDeclarationName(print, name, *this);
    } else {
        guard::ctor _(print, "Nscoped", false);
        printNestedName(print, nn, loc) << fmt::nbsp;
        return structured::printDeclarationName(print, name, *this);
    }
}

fmt::Formatter &ClangPrinter::printUnresolvedName(
    CoqPrinter &print, NestedNameSpecifierArg nn,
    const DeclarationName &name,
    llvm::ArrayRef<clang::TemplateArgumentLoc> template_args, loc::loc loc) {
    if (template_args.empty())
        return printUnresolvedName(print, nn, name, loc);
    else {
        guard::ctor _(print, "Ninst", false);
        printUnresolvedName(print, nn, name, loc) << fmt::nbsp;
        return printTemplateArgs(print, template_args);
    }
}

fmt::Formatter &ClangPrinter::printUnresolvedName(
    CoqPrinter &print, NestedNameSpecifierArg nn,
    const DeclarationName &name,
    llvm::ArrayRef<clang::TemplateArgument> template_args, loc::loc loc) {
    if (template_args.empty())
        return printUnresolvedName(print, nn, name, loc);
    else {
        guard::ctor _(print, "Ninst", false);
        printUnresolvedName(print, nn, name, loc) << fmt::nbsp;
        return printTemplateArgs(print, template_args);
    }
}
