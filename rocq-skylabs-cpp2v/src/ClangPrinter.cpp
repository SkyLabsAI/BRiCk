/*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "ClangPrinter.hpp"
#include "Assert.hpp"
#include "CoqPrinter.hpp"
#include "Formatter.hpp"
#include "Logging.hpp"
#include <clang/AST/ASTContext.h>
#include <clang/AST/ASTLambda.h>
#include <clang/AST/Attr.h>
#include <clang/AST/Decl.h>
#include <clang/AST/DeclCXX.h>
#include <clang/AST/DeclTemplate.h>
#include <clang/AST/ExprCXX.h>
#include <clang/AST/Mangle.h>
#include <clang/AST/TemplateBase.h>
#include <clang/Frontend/CompilerInstance.h>
#include <llvm/ADT/STLExtras.h>
#include <llvm/ADT/SmallVector.h>
#include <optional>

using namespace clang;

const char *templateArgumentKindName(TemplateArgument::ArgKind);

ClangPrinter::ClangPrinter(clang::CompilerInstance *compiler,
                           clang::ASTContext *context, Trace::Mask trace,
                           bool comment, bool typedefs)
    : compiler_(compiler), context_(context), trace_(trace), comment_{comment},
      typedefs_{typedefs} {
    mangleContext_ =
        ItaniumMangleContext::create(*context, compiler->getDiagnostics());
}

unsigned ClangPrinter::getTypeSize(const BuiltinType *t) const {
    return this->context_->getTypeSize(t);
}

std::optional<std::pair<const CXXRecordDecl *, clang::Qualifiers>>
ClangPrinter::getLambdaClass() const {
    // Only the call operator is the body of the lambda. The other members of
    // the closure type (its special members) use [this] and the fields as
    // any class does.
    if (auto md = dyn_cast_or_null<CXXMethodDecl>(getDecl());
        md && isLambdaCallOperator(md)) {
        auto lambda = md->getParent();
        {
            Qualifiers cv;
            if (md->isConst())
                cv.addConst();
            if (md->isVolatile())
                cv.addVolatile();
            return {{lambda, cv}};
        }
    }
    return std::nullopt;
}

fmt::Formatter &ClangPrinter::printParamName(CoqPrinter &print,
                                             const ParmVarDecl *decl) {
    if (trace(Trace::Name))
        trace("printParamName", loc::of(decl));

    always_assert(decl->getDeclContext()->isFunctionOrMethod() &&
                  "function or method");
    if (auto fd = dyn_cast_or_null<FunctionDecl>(decl->getDeclContext())) {
        int i = 0;
        clang::IdentifierInfo *info = nullptr;
        unsigned offset = 0;
        for (auto p : fd->parameters()) {
            if (p->getIdentifier() == info) {
                offset++;
            } else
                offset = 0;
            if (p == decl) {
                if (decl->getIdentifier()) {
                    print.output() << "\"";
                    decl->printName(print.output().raw());
                    if (offset)
                        print.output() << "..." << offset;
                    return print.output() << "\"";
                } else {
                    return print.output() << "(localname.anon " << i << ")";
                }
            }
            info = p->getIdentifier();
            ++i;
        }
    }
    llvm::errs() << "failed to find parameter\n";
    auto loc = loc::of(decl);
    error_prefix(logging::fatal(), loc) << "error: cannot find parameter\n";
    debug_dump(loc);
    logging::die();
    return print.output();
}

fmt::Formatter &ClangPrinter::printValCat(CoqPrinter &print, const Expr *d) {
    if (trace(Trace::Type))
        trace("printValCat", loc::of(d));

    // note(gmm): Classify doesn't work on dependent types which occur in
    // templates that clang can't completely eliminate.

    if (print.templates()) {
        if (d->isLValue())
            print.output() << "Lvalue";
        else if (d->isPRValue())
            print.output() << "Prvalue";
        else if (d->isXValue())
            print.output() << "Xvalue";
        else {
            auto loc = loc::of(d);
            error_prefix(logging::fatal(), loc)
                << "error: cannot determine value category\n";
            debug_dump(loc);
            logging::die();
        }
        return print.output();
    }

    auto Class = d->Classify(*this->context_);
    if (Class.isLValue()) {
        print.output() << "Lvalue";
    } else if (Class.isXValue()) {
        print.output() << "Xvalue";
    } else if (Class.isPRValue()) {
        print.output() << "Prvalue";
    } else {
        always_assert(false);
        // fatal("unknown value category");
    }
    return print.output();
}

// TODO: this function has a lot of issues with it.
fmt::Formatter &
ClangPrinter::printTemplateTypeParamRef(CoqPrinter &print,
                                        const TemplateTypeParmDecl *decl,
                                        loc::loc loc) {
    if (trace(Trace::Name)) {
        trace("printTemplateTypeParamRef", loc::refine(loc, decl));
    }

    if (!decl)
        return printTemplateTypeParamRef(print, 0, 0, loc);

    guard::ctor _{print, "Tparam", false};
    if (auto id = decl->getIdentifier()) {
        return print.str(id->getName());
    } else {
        auto name = (Twine("__type_") + Twine(decl->getDepth()) + "_" +
                     Twine(decl->getIndex()))
                        .str();
        return print.str(name);
    }
}

namespace {

struct ResolvedTemplateParamRef {
    enum class Kind : unsigned {
        TypeParam,
        ValueParam,
        TemplateTemplateParam,
        TemplateArg,
        NotFound,
    };

    Kind kind{Kind::NotFound};
    const NamedDecl *param{nullptr};
    TemplateArgument arg{};

    static const char *stringOfKind(Kind k) {
        switch (k) {
        case Kind::TypeParam:
            return "type template parameter";
        case Kind::ValueParam:
            return "non-type template parameter";
        case Kind::TemplateTemplateParam:
            return "template-template parameter";
        case Kind::TemplateArg:
            return "template argument";
        case Kind::NotFound:
            return "template parameter";
        }
        always_assert(false);
    }

    static ResolvedTemplateParamRef typeParam(const TemplateTypeParmDecl *p) {
        return {Kind::TypeParam, p};
    }

    static ResolvedTemplateParamRef valueParam(const NonTypeTemplateParmDecl *p) {
        return {Kind::ValueParam, p};
    }

    static ResolvedTemplateParamRef
    templateTemplateParam(const TemplateTemplateParmDecl *p) {
        return {Kind::TemplateTemplateParam, p};
    }

    static ResolvedTemplateParamRef templateArg(TemplateArgument arg) {
        return {Kind::TemplateArg, nullptr, arg};
    }
};

static const Decl *parentDecl(const Decl *d) {
    auto dc = d->getDeclContext();
    return dc == nullptr ? nullptr : Decl::castFromDeclContext(dc);
}

static std::string templateParamRefName(const NamedDecl *decl, unsigned depth,
                                        unsigned index) {
    if (!decl)
        return (Twine("template parameter ") + Twine(depth) + "_" +
                Twine(index))
            .str();
    if (auto name = decl->getNameAsString(); !name.empty())
        return name;
    return (Twine(decl->getDeclKindName()) + " " + Twine(depth) + "_" +
            Twine(index))
        .str();
}

static std::optional<ResolvedTemplateParamRef>
findTemplateParamRef(const TemplateParameterList *list, unsigned depth,
                     unsigned index) {
    if (!list)
        return std::nullopt;

    for (auto i : list->asArray()) {
        if (auto tpd = dyn_cast<TemplateTypeParmDecl>(i)) {
            if (tpd->getDepth() == depth && tpd->getIndex() == index)
                return ResolvedTemplateParamRef::typeParam(tpd);
        } else if (auto tpd = dyn_cast<NonTypeTemplateParmDecl>(i)) {
            if (tpd->getDepth() == depth && tpd->getIndex() == index)
                return ResolvedTemplateParamRef::valueParam(tpd);
        } else if (auto tpd = dyn_cast<TemplateTemplateParmDecl>(i)) {
            if (tpd->getDepth() == depth && tpd->getIndex() == index)
                return ResolvedTemplateParamRef::templateTemplateParam(tpd);
        }
    }

    return std::nullopt;
}

static void dumpTemplateParamRefSearch(const Decl *d, unsigned depth,
                                       unsigned index) {
    llvm::errs() << "Looking for depth=" << depth << " index=" << index
                 << "\n";
    for (auto xx = d; xx; xx = parentDecl(xx)) {
        llvm::errs() << xx->getDeclKindName();
        if (auto nd = dyn_cast<NamedDecl>(xx))
            llvm::errs() << " " << nd->getNameAsString();
        llvm::errs() << "\n";
    }
}

static ResolvedTemplateParamRef
resolveTemplateParamRef(const Decl *start, unsigned depth, unsigned index,
                        loc::loc loc, ClangPrinter &cprint) {
    for (auto d = start; d; d = parentDecl(d)) {
        if (auto psd = dyn_cast<ClassTemplatePartialSpecializationDecl>(d)) {
            if (auto r =
                    findTemplateParamRef(psd->getTemplateParameters(), depth,
                                         index))
                return *r;
        } else if (auto fd = dyn_cast<FunctionDecl>(d)) {
            if (auto y = fd->getTemplateSpecializationArgs()) {
                auto ary = y->asArray();
                if (index >= ary.size()) {
                    // NOTE: this is debugging code
                    dumpTemplateParamRefSearch(d, depth, index);
                    always_assert(false);
                }
                return ResolvedTemplateParamRef::templateArg(ary[index]);
            } else if (auto x = fd->getDescribedTemplateParams()) {
                if (auto r = findTemplateParamRef(x, depth, index))
                    return *r;
            }
        } else if (auto rd = dyn_cast<CXXRecordDecl>(d)) {
            if (auto r =
                    findTemplateParamRef(rd->getDescribedTemplateParams(),
                                         depth, index))
                return *r;
        } else if (auto tad = dyn_cast<TypeAliasDecl>(d)) {
            if (auto r =
                    findTemplateParamRef(tad->getDescribedTemplateParams(),
                                         depth, index))
                return *r;
        } else if (auto vd = dyn_cast<VarDecl>(d)) {
            if (auto r =
                    findTemplateParamRef(vd->getDescribedTemplateParams(),
                                         depth, index))
                return *r;
        } else if (isa<TypedefDecl>(d)) {
        } else {
            logging::verbose() << "resolveTemplateParamRef: Skipping over '"
                               << d->getDeclKindName() << "'\n";
        }
    }

    cprint.error_prefix(logging::debug(), loc)
        << "error: could not infer template parameter name at depth " << depth
        << ", index " << index << "\n";
    cprint.debug_dump(loc);
    // logging::die();

    return {};
}

static fmt::Formatter &
printWrongTemplateParamRefKind(CoqPrinter &print, const char *ctor,
                               StringRef description, const NamedDecl *decl,
                               unsigned depth, unsigned index) {
    guard::ctor _{print, ctor, false};
    std::string msg = description.str();
    msg += " ";
    msg += templateParamRefName(decl, depth, index);
    return print.str(msg);
}

static fmt::Formatter &
printUnsupportedTemplateArgument(CoqPrinter &print, const char *ctor,
                                 TemplateArgument::ArgKind kind) {
    guard::ctor _{print, ctor, false};
    std::string msg = "TemplateParam ";
    msg += templateArgumentKindName(kind);
    return print.str(msg);
}

} // namespace

fmt::Formatter &ClangPrinter::printTemplateTypeParamRef(CoqPrinter &print,
                                                        unsigned depth,
                                                        unsigned index,
                                                        loc::loc loc) {
    if (trace(Trace::Name)) {
        trace("printTemplateTypeParamRef", loc)
            << " depth=" << depth << " index=" << index << "\n";
    }

    auto ref = resolveTemplateParamRef(decl_, depth, index, loc, *this);
    switch (ref.kind) {
    case ResolvedTemplateParamRef::Kind::TypeParam: {
        guard::ctor _{print, "Tparam", false};
        return print.str(templateParamRefName(ref.param, depth, index));
    }
    case ResolvedTemplateParamRef::Kind::TemplateArg: {
        auto &&v = ref.arg;
        switch (v.getKind()) {
        case TemplateArgument::ArgKind::Type:
            return printQualType(print, v.getAsType(), loc);
        default:
            return printUnsupportedTemplateArgument(print, "Tunsupported",
                                                   v.getKind());
        }
    }
    case ResolvedTemplateParamRef::Kind::NotFound: {
        guard::ctor _{print, "Tunsupported"};
        return print.str("type template parameter");
    }
    default:
        return printWrongTemplateParamRefKind(
            print, "Tunsupported",
            ResolvedTemplateParamRef::stringOfKind(ref.kind), ref.param, depth,
            index);
    }
    always_assert(false);
}

fmt::Formatter &ClangPrinter::printTemplateValueParamRef(CoqPrinter &print,
                                                         unsigned depth,
                                                         unsigned index,
                                                         const Expr *expr,
                                                         loc::loc loc) {
    if (trace(Trace::Name)) {
        trace("printTemplateValueParamRef", loc)
            << " depth=" << depth << " index=" << index << "\n";
    }

    auto unsupportedValue = [&](StringRef message) -> fmt::Formatter & {
        guard::ctor _{print, "Eunsupported"};
        print.str(message) << fmt::nbsp;
        return printDeclType(print, expr);
    };

    auto ref = resolveTemplateParamRef(decl_, depth, index, loc, *this);
    switch (ref.kind) {
    case ResolvedTemplateParamRef::Kind::ValueParam: {
        guard::ctor _{print, "Eparam", false};
        return print.str(templateParamRefName(ref.param, depth, index));
    }
    case ResolvedTemplateParamRef::Kind::TemplateArg: {
        auto &&v = ref.arg;
        switch (v.getKind()) {
        case TemplateArgument::ArgKind::Integral: {
            guard::ctor _{print, "Eint"};
            print.output() << v.getAsIntegral() << fmt::nbsp;
            return printQualType(print, v.getIntegralType(), loc);
        }
        case TemplateArgument::ArgKind::Expression:
            return printExpr(print, v.getAsExpr());
        default:
            return unsupportedValue(std::string("TemplateParam ") +
                                    templateArgumentKindName(v.getKind()));
        }
    }
    case ResolvedTemplateParamRef::Kind::NotFound: {
        return unsupportedValue("template parameter");
    }
    default:
        return unsupportedValue(
            std::string(ResolvedTemplateParamRef::stringOfKind(ref.kind)) + " " +
            templateParamRefName(ref.param, depth, index));
    }
    always_assert(false);
}

fmt::Formatter &ClangPrinter::printField(CoqPrinter &print,
                                         const ValueDecl *decl) {
    if (trace(Trace::Decl))
        trace("printField", loc::of(decl));

    return printName(print, *decl);
}

std::string ClangPrinter::sourceLocation(const SourceLocation loc) const {
    return loc.printToString(this->context_->getSourceManager());
}

std::string ClangPrinter::sourceRange(const SourceRange sr) const {
    return sr.printToString(this->context_->getSourceManager());
}

bool ClangPrinter::initializesClass(const Expr *e) {
    return e->isPRValue() && e->getType()->isRecordType();
}

const VarDecl *ClangPrinter::elidableVariable(const Expr *init) const {
    if (!initializesClass(init))
        return nullptr;
    // [IgnoreUnlessSpelledInSource] removes the implicit nodes: casts,
    // constructor calls and calls of conversion functions with the source range
    // of their operand. It does not remove the call of a conversion function
    // with an explicit object parameter, which is a plain [CallExpr].
    auto e = init->IgnoreUnlessSpelledInSource();
    while (auto call = dyn_cast<CallExpr>(e)) {
        if (!isa_and_nonnull<CXXConversionDecl>(call->getCalleeDecl()) ||
            call->getNumArgs() != 1 ||
            call->getArg(0)->getSourceRange() != call->getSourceRange())
            break;
        e = call->getArg(0)->IgnoreUnlessSpelledInSource();
    }
    // [IgnoreParens] also removes <<__extension__>>.
    auto name = dyn_cast<DeclRefExpr>(e->IgnoreParens());
    // A variable of an enclosing function (a lambda capture) is not an
    // automatic variable of this function.
    if (!name || name->refersToEnclosingVariableOrCapture())
        return nullptr;
    auto vd = dyn_cast<VarDecl>(name->getDecl());
    if (!vd || !vd->hasLocalStorage() || isa<ParmVarDecl>(vd) ||
        vd->isExceptionVariable() || vd->getType().isVolatileQualified() ||
        !context_->hasSameUnqualifiedType(vd->getType(), init->getType()))
        return nullptr;
    return vd;
}

const Decl *ClangPrinter::getDecl() const { return decl_; }

const FunctionDecl *ClangPrinter::getFunction() const {
    return dyn_cast_or_null<FunctionDecl>(decl_);
}

llvm::raw_ostream &ClangPrinter::debug_dump(loc::loc loc) {
    return logging::debug() << loc::dump(loc, getContext(), getDecl());
}

llvm::raw_ostream &ClangPrinter::error_prefix(llvm::raw_ostream &os,
                                              loc::loc loc) {
    return os << loc::prefix(loc, getContext(), getDecl());
}

llvm::raw_ostream &ClangPrinter::trace(StringRef whence, loc::loc loc) {
    auto &os = llvm::errs();
    os << "[TRACE] " << whence;
    auto decl = getDecl();
    if (loc::can_trace(loc, decl))
        os << " " << loc::trace(loc, getContext(), decl);
    return os << "\n";
}

/// Attributes without effect on the abstract machine, which cpp2v does not
/// record. Every other attribute is preserved in the AST, so that a new or
/// unexpected attribute is not silently dropped: keep this list explicit and
/// add a kind only after checking that it cannot change behaviour. In
/// particular `section` (per-CPU data in NOVA), `aligned` (except on types,
/// see `skipAttr`), `packed`, `asm` labels and `internal_linkage` are
/// deliberately absent.
bool ClangPrinter::isNoOpAttr(attr::Kind kind) {
    switch (kind) {
    // Diagnostics only.
    case attr::WarnUnusedResult:
    case attr::Unused:
    case attr::Deprecated:
    case attr::Unavailable:
    case attr::Format:
    case attr::FormatArg:
    case attr::DiagnoseIf:
    // Code generation and placement hints.
    case attr::AlwaysInline:
    case attr::NoInline:
    case attr::Cold:
    case attr::Hot:
    case attr::Flatten:
    case attr::MinSize:
    case attr::OptimizeNone:
    case attr::NoMerge:
    case attr::Used:
    // Symbol visibility and import/export.
    case attr::Visibility:
    case attr::TypeVisibility:
    case attr::DLLImport:
    case attr::DLLExport:
    case attr::ExcludeFromExplicitInstantiation:
    case attr::AbiTag: // TODO: not an actual no-op, this belongs in function names
    // Instrumentation and debug information.
    case attr::NoSanitize:
    case attr::NoStackProtector:
    case attr::NoDebug:
    case attr::Annotate:
    // Thread-safety analysis annotations (checked by clang only).
    case attr::AcquireCapability:
    case attr::ReleaseCapability:
    case attr::RequiresCapability:
    case attr::TryAcquireCapability:
    case attr::AssertCapability:
    case attr::LocksExcluded:
    case attr::LockReturned:
    case attr::GuardedBy:
    case attr::PtGuardedBy:
    case attr::AcquiredBefore:
    case attr::AcquiredAfter:
    case attr::Capability:
    case attr::ScopedLockable:
    case attr::NoThreadSafetyAnalysis:
    // Already reflected elsewhere in the AST (`override`/`final` keywords;
    // overload resolution is done by clang).
    case attr::Override:
    case attr::Final:
    case attr::EnableIf:
    case attr::Overloadable:
    // Compile-time only.
    case attr::ConstInit:
    case attr::Availability:
    // Markers on builtins and library types.
    case attr::Builtin:
    case attr::NoBuiltin:
    case attr::Owner:
    case attr::Pointer:
        return true;
    default:
        return false;
    }
}

/// The name of an attribute's kind (e.g. `Section`, `Weak`,
/// `CXX11NoReturn`). Unlike the written name, it exists for implicit
/// attributes and is the same for every spelling of the attribute.
static StringRef attrKindName(attr::Kind kind) {
    switch (kind) {
#define ATTR(X)                                                                \
    case attr::X:                                                              \
        return #X;
#include "clang/Basic/AttrList.inc"
    }
    return "Unknown";
}

/// Whether to skip attribute `a` of `decl`: no-op attributes
/// (`isNoOpAttr`), and the implicit attributes that
/// clang attaches to builtins (e.g. `NoThrow`,
/// `Const` on `__builtin_popcount`) and to implicitly declared functions
/// (e.g. `ReturnsNonNull`, `AllocSize`, `AllocAlign` on the replaceable
/// `operator new`). BRiCk models builtins and the replaceable allocation
/// functions itself, and those models must already respect the guarantees
/// that these attributes encode. Explicit attributes on such declarations
/// are kept.
///
/// TODO: revisit skipping implicit attributes on builtins and implicit
/// declarations once BRiCk supports these attributes (e.g. `ReturnsNonNull`,
/// `AllocSize`, `AllocAlign`, `Const`), so that the models are checked
/// against them instead of trusted.
///
/// On a type (`onType`), `aligned` is skipped too: cpp2v accounts for a
/// type's alignment itself, by `Trealigned` objects, Clang's constant for
/// `alignof`, and unsupported accesses through over-aligned types and
/// aligned allocation, all on the underlying type it prints.
static bool skipAttr(const Decl &decl, const Attr &a, bool onType) {
    if (ClangPrinter::isNoOpAttr(a.getKind()))
        return true;
    if (onType && a.getKind() == attr::Aligned)
        return true;
    if (a.isImplicit()) {
        if (decl.isImplicit())
            return true;
        if (auto fd = dyn_cast<FunctionDecl>(&decl);
            fd && fd->getBuiltinID() != 0)
            return true;
    }
    return false;
}

fmt::Formatter &ClangPrinter::printAttr(CoqPrinter &print, attr::Kind kind,
                                        const Attr *a) {
    // Implicit attributes (e.g. on builtins) have no source spelling.
    std::string pretty;
    if (a && !a->isImplicit()) {
        llvm::raw_string_ostream os(pretty);
        a->printPretty(os, getContext().getPrintingPolicy());
        os.flush();
    }
    guard::ctor _(print, "attr.Other", false);
    print.str(attrKindName(kind)) << fmt::nbsp;
    return print.str(StringRef(pretty).trim());
}

bool ClangPrinter::hasPrintedAttrs(const clang::Decl &decl, bool onType) {
    return llvm::any_of(decl.attrs(), [&](const Attr *a) {
        return a && !skipAttr(decl, *a, onType);
    });
}

/// Function attributes with a model in `attr.t`.
static bool isModelledFnAttr(attr::Kind kind) {
    switch (kind) {
    case attr::NoReturn:
    case attr::CXX11NoReturn:
    case attr::C11NoReturn:
    case attr::NonNull:
    case attr::ReturnsNonNull:
        return true;
    default:
        return false;
    }
}

fmt::Formatter &ClangPrinter::printAttrs(CoqPrinter &print,
                                         const clang::Decl &decl,
                                         bool onType) {
    // Modelled attributes are only recorded on functions and methods.
    auto fd = onType ? nullptr : dyn_cast<FunctionDecl>(&decl);
    auto kept = [&](const Attr *a) {
        return a && !skipAttr(decl, *a, onType);
    };

    // `nonnull` parameter indices, 0-based into the explicit parameters
    // (i.e. excluding `this`), as `ParamIdx::getASTIndex` numbers them.
    llvm::SmallVector<unsigned, 4> nonnull;
    bool noreturn = false, returns_nonnull = false;
    if (fd) {
        // Clang ignores (with a warning) `nonnull` on non-pointer parameters.
        auto add = [&](unsigned idx) {
            if (idx < fd->getNumParams() &&
                fd->getParamDecl(idx)->getType()->isAnyPointerType() &&
                !llvm::is_contained(nonnull, idx))
                nonnull.push_back(idx);
        };
        for (const Attr *a : decl.attrs()) {
            if (!kept(a))
                continue;
            switch (a->getKind()) {
            case attr::NoReturn:
            case attr::CXX11NoReturn:
            case attr::C11NoReturn:
                noreturn = true;
                break;
            case attr::ReturnsNonNull:
                returns_nonnull = true;
                break;
            case attr::NonNull: {
                auto nn = cast<NonNullAttr>(a);
                if (nn->args_size() == 0) {
                    // The argument-less spelling applies to every pointer
                    // parameter.
                    for (unsigned i = 0; i < fd->getNumParams(); ++i)
                        add(i);
                } else {
                    for (auto idx : nn->args())
                        add(idx.getASTIndex());
                }
                break;
            }
            default:
                break;
            }
        }
        for (unsigned i = 0; i < fd->getNumParams(); ++i)
            if (auto a = fd->getParamDecl(i)->getAttr<NonNullAttr>();
                a && (!a->isImplicit() ||
                      (!fd->isImplicit() && fd->getBuiltinID() == 0)))
                add(i);
        llvm::sort(nonnull);
        // `noreturn` can also come from the function type (e.g. a
        // declaration through a typedef of a `noreturn` function type);
        // as for attributes, not on builtins and implicit declarations.
        if (auto ft = fd->getType()->getAs<FunctionType>();
            ft && ft->getNoReturnAttr() && !fd->isImplicit() &&
            fd->getBuiltinID() == 0)
            noreturn = true;
    }

    auto others = llvm::make_filter_range(decl.attrs(), [&](const Attr *a) {
        return kept(a) && !(fd && isModelledFnAttr(a->getKind()));
    });
    if (!noreturn && nonnull.empty() && !returns_nonnull && others.empty())
        return print.output() << "nil";

    guard::list _(print);
    if (noreturn) {
        print.output() << "attr.Noreturn";
        print.cons();
    }
    if (!nonnull.empty()) {
        {
            guard::ctor _(print, "attr.Nonnull", false);
            print.list(nonnull,
                       [&](unsigned i) { print.output() << i << "%N"; });
        }
        print.cons();
    }
    if (returns_nonnull) {
        print.output() << "attr.Returns_nonnull";
        print.cons();
    }
    for (const Attr *a : others) {
        printAttr(print, a->getKind(), a);
        print.cons();
    }
    return print.output();
}

fmt::Formatter &ClangPrinter::printVariadic(CoqPrinter &print, bool va) const {
    return print.output() << (va ? "Ar_Variadic" : "Ar_Definite");
}

fmt::Formatter &
ClangPrinter::printExceptionSpec(CoqPrinter &print,
                                 const clang::FunctionDecl &decl) {
    static constexpr auto NO_THROW = "exception_spec.NoThrow";
    static constexpr auto MAY_THROW = "exception_spec.MayThrow";
    static constexpr auto UNKNOWN = "exception_spec.Unknown";
    auto fpt = decl.getFunctionType()->getAs<FunctionProtoType>();

    auto defaults_to_noexcept = [&]() {
        if (isa<CXXDestructorDecl>(decl))
            return true;
        if (auto ctor = dyn_cast<CXXConstructorDecl>(&decl)) {
            return ctor->isDefaultConstructor() || ctor->isCopyConstructor() ||
                   ctor->isMoveConstructor();
        }
        if (auto mem = dyn_cast<CXXMethodDecl>(&decl)) {
            return mem->isCopyAssignmentOperator() ||
                   mem->isMoveAssignmentOperator();
        }
        return false;
    };

    if (!fpt)
        return print.output() << UNKNOWN;

    if constexpr (ClangPrinter::debug) {
        llvm::errs() << decl.getQualifiedNameAsString() << "@"
                     << (void *)(&decl) << " exception info "
                     << fpt->getExceptionSpecType() << "\n";
    }

    switch (fpt->getExceptionSpecType()) {
    case EST_Dynamic: {
        // This is incorrect
        logging::unsupported()
            << "UNSUPPORTED: throws() at "
            << decl.getLocation().printToString(compiler_->getSourceManager())
            << ".\n";
        return print.output() << UNKNOWN;
    }

    case EST_None: {
        // In C++, certain functions are implicitly declared no-throw, e.g.
        // default constructors.
        // For concrete functions, [EST_BasicNoexcept] is used to track
        // these, but this not the case for templates.
        // To make the decision robust we use [UNKNOWN] when we are in
        // a dependent context for these functions
        if (decl.isDependentContext() && defaults_to_noexcept()) {
            return print.output() << UNKNOWN;
        }
    }
        [[fallthrough]];
    case EST_MSAny:
        [[fallthrough]];
    case EST_NoexceptFalse:
        return print.output() << MAY_THROW;

    case EST_DynamicNone: // throw(), not enforced
        [[fallthrough]];
    case EST_NoThrow: // __declspec(nothrow); throwing exceptions from such
                      // functions is UB.
        // -
        // https://learn.microsoft.com/en-us/cpp/cpp/nothrow-cpp?view=msvc-170
        // - https://archive.is/frXcn /
        // https://devblogs.microsoft.com/oldnewthing/20180928-00/?p=99855
        [[fallthrough]];
    case EST_BasicNoexcept:
        [[fallthrough]];
    case EST_NoexceptTrue:
        return print.output() << NO_THROW;

    case EST_DependentNoexcept:
        [[fallthrough]];
    case EST_Unparsed:
        return print.output() << UNKNOWN;

    case EST_Unevaluated:
        [[fallthrough]];
    case EST_Uninstantiated:
        // Clang defers the exception specification of defaulted and
        // implicit special members, defaulted comparisons, inheriting
        // constructors and destructors without a noexcept-specifier
        // (EST_Unevaluated), and the noexcept-specifier of a specialization
        // of a templated function (EST_Uninstantiated), until it is needed
        // ([except.spec]p13, [temp.inst]). Clang resolves it whenever it is
        // needed, in particular for every function that is defined, used or
        // selected by overload resolution. So an unresolved specification
        // here is one that this translation unit does not need, and cpp2v
        // must not resolve it (e.g. with `Sema::ResolveExceptionSpec`):
        // that can instantiate an ill-formed default member initializer or
        // noexcept-specifier and reject a valid translation unit
        // (BRiCk#507).
        logging::log(logging::Level::VERBOSER)
            << "Unresolved exception specification on "
            << decl.getQualifiedNameAsString()
            << " (clang value = " << fpt->getExceptionSpecType() << ")\n";
        return print.output() << UNKNOWN;
    }
    llvm_unreachable("unexpected exception specification kind");
}

fmt::Formatter &ClangPrinter::printCallingConv(CoqPrinter &print,
                                               clang::CallingConv cc,
                                               loc::loc loc) {
#define PRINT(x)                                                               \
    case CallingConv::x:                                                       \
        print.output() << #x;                                                  \
        break;
#define OVERRIDE(x, y)                                                         \
    case CallingConv::x:                                                       \
        print.output() << #y;                                                  \
        break;
    switch (cc) {
        PRINT(CC_C);
        OVERRIDE(CC_X86RegCall, CC_RegCall);
        OVERRIDE(CC_Win64, CC_MsAbi);
#if 0
	PRINT(CC_X86StdCall);
	PRINT(CC_X86FastCall);
	PRINT(CC_X86ThisCall);
	PRINT(CC_X86VectorCall);
	PRINT(CC_X86Pascal);
	PRINT(CC_X86_64SysV);
	PRINT(CC_AAPCS);
	PRINT(CC_AAPCS_VFP);
	PRINT(CC_IntelOclBicc);
	PRINT(CC_SpirFunction);
	PRINT(CC_OpenCLKernel);
	PRINT(CC_Swift);
	PRINT(CC_PreserveMost);
	PRINT(CC_PreserveAll);
	PRINT(CC_AArch64VectorCall);
#endif
    default:
        error_prefix(logging::fatal(), loc)
            << "error: unsupported calling convention\n";
        debug_dump(loc);
        logging::die();
    }
    return print.output();
}

ClangPrinter ClangPrinter::withDecl(const clang::Decl *decl) const {
    return {*this, decl};
}
