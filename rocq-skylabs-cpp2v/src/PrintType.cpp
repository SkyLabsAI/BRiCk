/*
 * Copyright (c) 2020-2025 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "Assert.hpp"
#include "ClangPrinter.hpp"
#include "CoqPrinter.hpp"
#include "Logging.hpp"
#include "TypeVisitorWithArgs.h"
#include "config.hpp"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/DeclCXX.h"
#include "clang/AST/DeclTemplate.h"
#include "clang/AST/Mangle.h"
#include "clang/AST/Type.h"
#include "clang/Basic/Version.inc"
#include <Formatter.hpp>

using namespace clang;
using namespace fmt;

[[noreturn]] static void fatal(CoqPrinter &print, ClangPrinter &cprint,
                               loc::loc loc, StringRef msg) {
    cprint.error_prefix(logging::fatal(), loc) << "error: " << msg << "\n";
    cprint.debug_dump(loc);
    print.die();
}

static void unsupported(CoqPrinter &print, ClangPrinter &cprint, loc::loc loc,
                        const Twine &msg, bool well_known = false) {
    if (!well_known || ClangPrinter::warn_well_known) {
        cprint.error_prefix(logging::unsupported(), loc)
            << "warning: unsupported " << msg << "\n";
        cprint.debug_dump(loc);
    }
    guard::ctor _(print, "Tunsupported", false);
    {
        std::string coqmsg;
        llvm::raw_string_ostream os{coqmsg};
        os << loc::describe(loc, cprint.getContext());
        print.str(coqmsg);
    }
}

static void unsupported_type(CoqPrinter &print, ClangPrinter &cprint,
                             const Type *type, bool well_known = false) {
    unsupported(print, cprint, loc::of(type), "type", well_known);
}

static std::string getTemplateTemplateParamName(
    const TemplateTemplateParmDecl &decl) {
    if (auto id = decl.getIdentifier())
        return id->getName().str();

    return (Twine("__template_") + Twine(decl.getDepth()) + "_" +
            Twine(decl.getIndex()))
        .str();
}

static bool mentionsRealigned(const ASTContext &ctxt, QualType t);

static QualType printedSugarStep(const Type *ty);
static std::optional<std::pair<const TypedefType *, uint64_t>>
alignedTypedefHead(const ASTContext &ctxt, QualType t);
static bool realignsUnderlying(const ASTContext &ctxt, const Type *head,
                               uint64_t align);

class PrintType
    : public TypeVisitor<PrintType, void, CoqPrinter &, ClangPrinter &> {
private:
    PrintType() = default;

public:
    static PrintType printer;

    void Visit(const Type *type, CoqPrinter &print, ClangPrinter &cprint) {
        // The shared definition of a type that prints with [Trealigned] keeps
        // it, while a name erases it.
        if ((cprint.eraseAlignment &&
             mentionsRealigned(cprint.getContext(), QualType(type, 0))) ||
            not print.reference(type))
            TypeVisitor<PrintType, void, CoqPrinter &, ClangPrinter &>::Visit(
                type, print, cprint);
    }

    void VisitType(const Type *type, CoqPrinter &print, ClangPrinter &cprint) {
        // Look through sugar that has no case here if it hides a function type,
        // for example [__typeof__(void())]: BRiCk must see that a member is a
        // function (see [VisitMemberPointerType]).
        auto function = type->getAs<FunctionProtoType>();
        if (function && function != type)
            cprint.printType(print, function, loc::of(type));
        else
            unsupported_type(print, cprint, type);
    }

#define IGNORE(T)                                                              \
    void Visit##T(const T *type, CoqPrinter &print, ClangPrinter &cprint) {    \
        unsupported_type(print, cprint, type, /*well_known*/ true);            \
    }

    // Several of these are template TODOs

    IGNORE(BlockPointerType)
    IGNORE(PackExpansionType)
    IGNORE(VectorType)

    /// Type attributes are preserved as `Tattributed`, as are the
    /// attributes of a typedef at each use of the typedef (cpp2v prints the
    /// underlying type, where the typedef's attributes would vanish).
    /// No-op attributes are not printed (`ClangPrinter::isNoOpAttr`), nor
    /// is `aligned`, which cpp2v accounts for itself (see `skipAttr`).
    void VisitAttributedType(const AttributedType *type, CoqPrinter &print,
                             ClangPrinter &cprint) {
        printAttributedType(type, {}, print, cprint);
    }

    void printAttributedType(const AttributedType *type, Qualifiers quals,
                             CoqPrinter &print, ClangPrinter &cprint) {
        auto under =
            cprint.getContext().getQualifiedType(type->getModifiedType(), quals);
        if (type->getAttrKind() == attr::Aligned ||
            ClangPrinter::isNoOpAttr(type->getAttrKind())) {
            cprint.printQualType(print, under, loc::of(type));
            return;
        }
        guard::ctor _(print, "Tattributed", false);
        {
            guard::list _l(print);
            cprint.printAttr(print, type->getAttrKind(), type->getAttr());
            print.cons();
        }
        print.output() << fmt::nbsp;
        cprint.printQualType(print, under, loc::of(type));
    }

    static const char *getTransformName(UnaryTransformType::UTTKind k) {
        switch (k) {
#define TRANSFORM_TYPE_TRAIT_DEF(Enum, Str)                                    \
    case UnaryTransformType::UTTKind::Enum:                                    \
        return #Str;
#include "clang/Basic/TransformTypeTraits.def"
#undef TRANSFORM_TYPE_TRAIT_DEF
        default:
            return "unknown";
        }
    }

    void VisitDependentSizedArrayType(const DependentSizedArrayType *type,
                                      CoqPrinter &print, ClangPrinter &cprint) {
        guard::ctor _{print, "Tvariable_array"};
        cprint.printQualType(print, type->getElementType(), loc::of(type))
            << fmt::nbsp;
        cprint.printExpr(print, type->getSizeExpr());
    }

    void VisitDependentNameType(const DependentNameType *type,
                                CoqPrinter &print, ClangPrinter &cprint) {
        if (type->isSugared()) {
            cprint.printQualType(print, type->desugar(), loc::of(type));
        } else {
            guard::ctor _{print, "Tnamed"};
            cprint.printUnresolvedName(print, type->getQualifier(),
                                       DeclarationName{type->getIdentifier()},
                                       ArrayRef<TemplateArgument>{},
                                       loc::of(type));
            // type->dump();
            //  unsupported_type(print, cprint, type, true);
        }
    }
    void VisitUnaryTransformType(const UnaryTransformType *type,
                                 CoqPrinter &print, ClangPrinter &cprint) {
        if (type->isDependentType()) {
            // TODO: templates
            unsupported_type(print, cprint, type,
                             /*well_known*/ true);
            return;
        }

        switch (auto kind = type->getUTTKind()) {
        case UnaryTransformType::UTTKind::EnumUnderlyingType:

            // An `__underlying_type (type)` expression
            // where `type` is a scoped enumeration type.
            //
            // See:
            //
            // https://en.cppreference.com/w/cpp/utility/to_underlying
            // https://gcc.gnu.org/onlinedocs/gcc-11.1.0/gcc/Type-Traits.html

            print.ctor("@Tunderlying", false);
            break;

        default:
            print.ctor("@Tunary_xform", false);

            print.str(getTransformName(kind));
            print.output() << "%bs" << fmt::nbsp;
            break;
        }

        // The argument
        cprint.printQualType(print, type->getBaseType(), loc::of(type));
        print.output() << fmt::nbsp;

        // The result (can be null if dependent)
        cprint.printQualType(print, type->getUnderlyingType(), loc::of(type));
        print.end_ctor();
    }

    void VisitAutoType(const AutoType *type, CoqPrinter &print,
                       ClangPrinter &cprint) {
        if (type->isDeduced() && !type->isDependentType()) {
            cprint.printQualType(print, type->getDeducedType(), loc::of(type));
        } else {
            if (print.templates())
                print.output() << "Tauto";
            else
                unsupported_type(print, cprint, type, /*well_known*/ true);
        }
    }

    void VisitDeducedType(const DeducedType *type, CoqPrinter &print,
                          ClangPrinter &cprint) {
        if (type->isDeduced()) {
            auto ty = type->getDeducedType();
            if (ty.isNull()) {
                print.output() << "Tauto";
            } else {
                cprint.printQualType(print, ty, loc::of(type));
            }
        } else {
            unsupported_type(print, cprint, type);
        }
    }

    void VisitTemplateTypeParmType(const TemplateTypeParmType *type,
                                   CoqPrinter &print, ClangPrinter &cprint) {
        cprint.printTemplateTypeParamRef(print, type->getDecl(),
                                         loc::of(type));
    }

    void VisitEnumType(const EnumType *type, CoqPrinter &print,
                       ClangPrinter &cprint) {
        auto ed = type->getDecl()->getCanonicalDecl();
        print.ctor("Tenum", false);
        cprint.printName(print, ed, loc::of(type));
        print.end_ctor();
    }

    void VisitRecordType(const RecordType *type, CoqPrinter &print,
                         ClangPrinter &cprint) {
        print.ctor("Tnamed", false);
        cprint.printName(print, type->getDecl(), loc::of(type));
        print.end_ctor();
    }

    void VisitParenType(const ParenType *type, CoqPrinter &print,
                        ClangPrinter &cprint) {
        cprint.printQualType(print, type->getInnerType(), loc::of(type));
    }

    void VisitBuiltinType(const BuiltinType *type, CoqPrinter &print,
                          ClangPrinter &cprint) {
        switch (type->getKind()) {
#define CASE(x, str)                                                           \
    case BuiltinType::Kind::x:                                                 \
        print.output() << str;                                                 \
        break;
            CASE(Bool, "Tbool")
            CASE(Void, "Tvoid")
            CASE(NullPtr, "Tnullptr")
            CASE(SChar, "Tschar")
            CASE(UChar, "Tuchar")
            // Both [Char_S] and [Char_U] are representations of the C++ 'char'
            // type, but are used depending on the platform's choice of whether
            // 'char' is signed or not.
            CASE(Char_S, "Tchar")
            CASE(Char_U, "Tchar")
            CASE(WChar_S, "Twchar")
            CASE(WChar_U, "Twchar")
            CASE(Char16, "Tchar16")
            CASE(Char32, "Tchar32")
            CASE(Char8, "Tchar8")
            CASE(Short, "Tshort")
            CASE(UShort, "Tushort")
            CASE(Int, "Tint")
            CASE(UInt, "Tuint")
            CASE(Long, "Tlong")
            CASE(ULong, "Tulong")
            CASE(LongLong, "Tlonglong")
            CASE(ULongLong, "Tulonglong")
            CASE(Int128, "Tint128_t")
            CASE(UInt128, "Tuint128_t")
            CASE(Float, "Tfloat")
            CASE(Double, "Tdouble")
        case BuiltinType::Kind::LongDouble:
            unsupported(print, cprint, loc::of(type),
                        "long double: Clang layout is not supported by the current BRiCk Flongdouble model",
                        true);
            break;
            CASE(Float16, "Tfloat16")
            CASE(Float128, "Tfloat128")
#undef CASE
        case BuiltinType::Kind::Dependent:
            if (print.templates()) {
                print.output() << "Tauto";
            } else if (false) {
                // We prefer to keep going with Tunsupported
                using namespace logging;
                fatal()
                    << "Clang failed to resolve type, due to earlier errors or "
                       "unresolved templates\n"
                    << "Try fixing earlier errors, or ask for help. Aborting\n";
                die();
            } else
                unsupported_type(print, cprint, type, /*well_known*/ true);
            break;

        default:
            if (type->isSizelessBuiltinType()) {
                // TODO: This seems a bit random. Do we need
                // another type constructor?
                print.output() << fmt::lparen << "Tarch None \""
                               << type->getNameAsCString(
                                      cprint.getContext().getPrintingPolicy())
                               << "\"" << fmt::rparen;
                break;
            } else {
                unsupported(print, cprint, loc::of(type),
                            type->getNameAsCString(
                                cprint.getContext().getPrintingPolicy()));
            }
        }
    }

    void VisitLValueReferenceType(const LValueReferenceType *type,
                                  CoqPrinter &print, ClangPrinter &cprint) {
        print.ctor("Tref", false);
        cprint.printQualType(print, type->getPointeeType(), loc::of(type));
        print.end_ctor();
    }

    void VisitRValueReferenceType(const RValueReferenceType *type,
                                  CoqPrinter &print, ClangPrinter &cprint) {
        print.ctor("Trv_ref", false);
        cprint.printQualType(print, type->getPointeeType(), loc::of(type));
        print.end_ctor();
    }

    void VisitPointerType(const PointerType *type, CoqPrinter &print,
                          ClangPrinter &cprint) {
        print.ctor("Tptr", false);
        cprint.printQualType(print, type->getPointeeType(), loc::of(type));
        print.end_ctor();
    }

    /// Emit [Trealigned] when the attribute changes the alignment of the
    /// printed underlying type or that type is incomplete. An explicit
    /// alignment overrides earlier typedefs at the head of an alias chain.
    /// Keep its qualifiers outside and its nested types as written.
    void printAlignedTypedef(const TypedefType *type, QualType under,
                             uint64_t align, CoqPrinter &print,
                             ClangPrinter &cprint) {
        auto &ctxt = cprint.getContext();
        // Clang propagates an array's qualifiers to its element type. Keep
        // them there even when the qualifiers were written on an alias.
        auto array = ctxt.getAsArrayType(under);
        const Type *head = array ? array : under->getUnqualifiedDesugaredType();
        auto canon = under.getCanonicalType();
        const bool is_const = !array && canon.isConstQualified();
        const bool is_volatile = !array && canon.isVolatileQualified();
        if (is_const || is_volatile)
            print.ctor(is_const ? (is_volatile ? "Qconst_volatile" : "Qconst")
                                : "Qvolatile",
                       false);
        const bool realigned = realignsUnderlying(ctxt, head, align);
        if (realigned)
            print.ctor("Trealigned", false)
                << ctxt.toCharUnitsFromBits(align).getQuantity() << fmt::nbsp;
        cprint.printType(print, head, loc::of(type));
        if (realigned)
            print.end_ctor();
        if (is_const || is_volatile)
            print.end_ctor();
    }

    void VisitTypedefType(const TypedefType *type, CoqPrinter &print,
                          ClangPrinter &cprint) {
        printTypedefType(type, {}, print, cprint);
    }

    void printTypedefType(const TypedefType *type, Qualifiers quals,
                          CoqPrinter &print, ClangPrinter &cprint) {
        auto &ctxt = cprint.getContext();
        const auto *decl = type->getDecl();
        auto under = ctxt.getQualifiedType(
            decl->getCanonicalDecl()->getUnderlyingType(), quals);
        auto align =
            cprint.eraseAlignment
                ? std::nullopt
                : typedefAlign(cprint.getContext(), type);
        if (cprint.hasPrintedAttrs(*decl, /*onType*/ true)) {
            guard::ctor _(print, "Tattributed", false);
            cprint.printAttrs(print, *decl, /*onType*/ true) << fmt::nbsp;
            if (align)
                printAlignedTypedef(type, under, *align, print, cprint);
            else
                cprint.printQualType(print, under, loc::of(type));
            return;
        }
        if (align)
            return printAlignedTypedef(type, under, *align, print, cprint);
        if (PRINT_ALIAS) {
            print.ctor("@Talias", false);
            cprint.printName(print, type->getDecl(), loc::of(type));
            cprint.printQualType(print, under, loc::of(type));
            print.end_ctor();
        } else {
            cprint.printQualType(print, under, loc::of(type));
        }
    }

    void VisitFunctionProtoType(const FunctionProtoType *type,
                                CoqPrinter &print, ClangPrinter &cprint) {
        guard::ctor _1(print, "Tfunction");
        print.output() << (print.templates() ? "Mtype" : "type") << fmt::nbsp;
        cprint.printCallingConv(print, type->getCallConv(), loc::of(type))
            << fmt::nbsp;
        cprint.printVariadic(print, type->isVariadic()) << fmt::nbsp;
        cprint.printValueQualType(print, type->getReturnType(), loc::of(type))
            << fmt::nbsp;
        print.list(type->param_types(), [&](QualType i) {
            // Note that we do not need to print top-level qualifiers on
            // argument types
            cprint.printType(print, i.getTypePtr(), loc::of(type));
        });
    }

#if CLANG_VERSION_MAJOR < 22
    void VisitElaboratedType(const ElaboratedType *type, CoqPrinter &print,
                             ClangPrinter &cprint) {
        if (type->getNamedType().isNull()) {
            guard::ctor _{print, "Tunsupported"};
            print.str("elaborated type w/ null");
        } else {
            cprint.printQualType(print, type->getNamedType(), loc::of(type));
        }
    }
#endif

    void VisitConstantArrayType(const ConstantArrayType *type,
                                CoqPrinter &print, ClangPrinter &cprint) {
        print.ctor("Tarray", false);
        cprint.printQualType(print, type->getElementType(), loc::of(type));
        print.output() << fmt::nbsp << type->getSize().getLimitedValue();
        print.end_ctor();
    }

    void VisitSubstTemplateTypeParmType(const SubstTemplateTypeParmType *type,
                                        CoqPrinter &print,
                                        ClangPrinter &cprint) {
        cprint.printQualType(print, type->getReplacementType(), loc::of(type));
    }

    void VisitIncompleteArrayType(const IncompleteArrayType *type,
                                  CoqPrinter &print, ClangPrinter &cprint) {
        print.ctor("Tincomplete_array", false);
        cprint.printQualType(print, type->getElementType(), loc::of(type));
        print.end_ctor();
    }

    void VisitVariableArrayType(const VariableArrayType *type,
                                CoqPrinter &print, ClangPrinter &cprint) {
        print.ctor("Tvariable_array", false);
        cprint.printQualType(print, type->getElementType(), loc::of(type));
        print.output() << fmt::nbsp;
        cprint.printExpr(print, type->getSizeExpr());
        print.end_ctor();
    }

    void VisitDecayedType(const DecayedType *type, CoqPrinter &print,
                          ClangPrinter &cprint) {
        print.ctor("Tdecay_type", false);
        cprint.printQualType(print, type->getOriginalType(), loc::of(type));
        print.output() << fmt::nbsp;
        cprint.printQualType(print, type->getAdjustedType(), loc::of(type));
        print.end_ctor();
    }

    fmt::Formatter &printRiskyTypeComment(CoqPrinter &print, const Type *type,
                                          ClangPrinter &cprint) {
        if (ClangPrinter::debug && cprint.trace(Trace::Type)) {
            auto loc = loc::of(type);
            cprint.trace("printRiskyTypeComment", loc);
            std::string cmt;
            llvm::raw_string_ostream os{cmt};
            auto &context = cprint.getContext();
            os << "risky type";
            if (loc::can_describe(loc))
                os << ": " << loc::describe(loc, context);
            cprint.error_prefix(logging::unsupported(), loc)
                << "warning: " << cmt << "\n";
            return print.cmt(cmt);
        } else
            return print.output();
    }

    void VisitTemplateSpecializationType(const TemplateSpecializationType *type,
                                         CoqPrinter &print,
                                         ClangPrinter &cprint) {
        auto unsupported = [&]() {
            unsupported_type(print, cprint, type, /*well_known*/ true);
        };
        if (type->isTypeAlias()) {
            cprint.printQualType(print, type->getAliasedType(), loc::of(type));
        } else if (type->isSugared()) {
            cprint.printQualType(print, type->desugar(), loc::of(type));
        } else {

            /*
            TODO: See the comment in VisitInjectedClassNameType. We
            probably have to print the entire specialized scope, and not
            just this type.
            */
            auto temp = type->getTemplateName().getAsTemplateDecl();
            auto args = type->template_arguments();
            if (temp) {
                printRiskyTypeComment(print, type, cprint) << fmt::nbsp;
                if (auto ttp = dyn_cast<TemplateTemplateParmDecl>(temp)) {
                    guard::ctor _1(print, "Tparam_inst", false);
                    print.str(getTemplateTemplateParamName(*ttp)) << fmt::nbsp;
                    cprint.printTemplateArgs(print, args);
                } else {
                    guard::ctor _1(print, "Tnamed", false);
                    guard::ctor _2(print,
                                   "Ninst (* TemplateSpecializationType *)",
                                   false);
                    cprint.printName(print, *temp) << fmt::nbsp;
                    cprint.printTemplateArgs(print, args);
                }
            } else
                unsupported();
        }
    }

    void VisitDecltypeType(const DecltypeType *type, CoqPrinter &print,
                           ClangPrinter &cprint) {
        if (type->isSugared()) {
            // The guard ensure the type visitor terminates.
            cprint.printQualType(print, type->desugar(), loc::of(type));
        } else if (print.templates()) {
            auto which = isa<DeclRefExpr>(type->getUnderlyingExpr())
                             ? "Texprtype"
                             : "Tdecltype";
            guard::ctor _(print, which, false);
            cprint.printExpr(print, type->getUnderlyingExpr());
        } else
            unsupported_type(print, cprint, type, /*well_known*/ true);
    }

    void VisitTypeOfExprType(const TypeOfExprType *type, CoqPrinter &print,
                             ClangPrinter &cprint) {
        if (type->isSugared()) {
            // The guard ensure the type visitor terminates.
            cprint.printQualType(print, type->desugar(), loc::of(type));
        } else if (print.templates()) {
            /*
            TODO: Test whether we need printQualTypeOption here.
            */
            cprint.printQualType(print, type->getUnderlyingExpr()->getType(),
                                 loc::of(type));
        } else {
            unsupported_type(print, cprint, type);
        }
    }

    void VisitInjectedClassNameType(const InjectedClassNameType *type,
                                    CoqPrinter &print, ClangPrinter &cprint) {
        // PrintingPolicy p;
        // unsupported_type(print, cprint, type);

        // std::cerr << "VisitInjectedClassNameType: "
        // 		  // << type->getTemplateName()
        // 		  << " - " << type->getTemplateName(p).<< "\n";

        if (auto decl = type->getDecl()) {
            /*
            TODO: We probably have to make this smarter.

            Cobble up some examples and decide if there is a problem
            with always synthesizing arguments.

            Example idea: Print the type of a template in a
            (partially) specialized scope.

            Algorithm idea: We probably have have to walk up the
            declaration context chain, collecting a list of
            `TemplateArgument + TemplateParameter` entries, and
            synthesizing only those arguments that are "missing".
            */
            printRiskyTypeComment(print, type, cprint) << fmt::nbsp;
            guard::ctor _1(print, "Tnamed", false);
            // guard::ctor _2(print, "Ninst{InjectedClassNameType}", false);
            cprint.printName(print, *decl) << fmt::nbsp;
            // cprint.printTemplateArgsForDecl(print, *decl);
        } else {
            unsupported(print, cprint, loc::of(type),
                        "injected class name without declaration");
        }
    }

    /// The class of a pointer to member, as the program wrote it. Null if
    /// it is not a type.
    static const Type *
    getWrittenMemberPointerClass(const MemberPointerType *type) {
#if CLANG_VERSION_MAJOR >= 22
        auto nns = type->getQualifier();
        return nns && nns.getKind() == NestedNameSpecifier::Kind::Type
                   ? nns.getAsType()
                   : nullptr;
#elif CLANG_VERSION_MAJOR >= 21
        auto nns = type->getQualifier();
        return nns ? nns->getAsType() : nullptr;
#else
        return type->getClass();
#endif
    }

    /// The class of a pointer to member. The written class can be another one:
    /// - The type of `&D::x` for a member `x` of a base class `B` is
    ///   `int B::*` ([expr.unary.op]/3). Clang 21 and later keep `D`.
    /// - After `typedef const S CS;`, `int CS::*` is `int S::*`.
    /// The canonical type has the correct class. In a template, a dependent
    /// class stays as written, because canonical types have no parameter names.
    ///
    /// The result is the type of the definition of the class, if there is one.
    /// The name of a local class depends on the declaration (see
    /// [duplicate_index]): the class and its members have the name of the
    /// definition, but the canonical type can have the first declaration.
    static const Type *getMemberPointerClass(const MemberPointerType *type) {
        auto canon =
            type->getCanonicalTypeInternal()->castAs<MemberPointerType>();
        auto cls = getWrittenMemberPointerClass(canon);
        if (!cls || cls->isDependentType())
            return getWrittenMemberPointerClass(type);
        auto decl = cls->getAsCXXRecordDecl();
        auto def = decl ? decl->getDefinition() : nullptr;
        if (!def)
            return cls;
#if CLANG_VERSION_MAJOR >= 22
        return def->getASTContext()
            .getTagType(ElaboratedTypeKeyword::None, std::nullopt, def, false)
            .getTypePtr();
#else
        return def->getTypeForDecl();
#endif
    }

    void VisitMemberPointerType(const MemberPointerType *type,
                                CoqPrinter &print, ClangPrinter &cprint) {
        if (isUnalignedFunction(type->getPointeeType())) {
            unsupported(print, cprint, loc::of(type),
                        "pointer to __unaligned member function");
            return;
        }
        print.ctor("Tmember_pointer", false);
        if (auto cls = getMemberPointerClass(type))
            cprint.printType(print, cls, loc::of(type));
        else
            unsupported(print, cprint, loc::of(type),
                        "unresolved class type in MemberPointerType");
        print.output() << fmt::nbsp;
        cprint.printQualType(print, type->getPointeeType(), loc::of(type));
        print.end_ctor();
    }

    void VisitMacroQualifiedType(const MacroQualifiedType *type,
                                 CoqPrinter &print, ClangPrinter &cprint) {
        cprint.printQualType(print, type->getModifiedType(), loc::of(type));
    }

    void VisitUsingType(const UsingType *type, CoqPrinter &print,
                        ClangPrinter &cprint) {
        always_assert(type->isSugared());
#if CLANG_VERSION_MAJOR >= 22
        cprint.printQualType(print, type->desugar(), loc::of(type));
#else
        cprint.printQualType(print, type->getUnderlyingType(), loc::of(type));
#endif
    }

#if CLANG_VERSION_MAJOR >= 22
    void VisitPredefinedSugarType(const PredefinedSugarType *type,
                                  CoqPrinter &print, ClangPrinter &cprint) {
        always_assert(type->isSugared());
        cprint.printQualType(print, type->desugar(), loc::of(type));
    }
#endif
};

PrintType PrintType::printer;

fmt::Formatter &ClangPrinter::printType(CoqPrinter &print, const Type &type,
                                        loc::loc loc) {
    if (trace(Trace::Type))
        trace("printType", loc::refine(loc, type));
    __attribute__((unused)) auto depth = print.output().get_depth();
    PrintType::printer.Visit(&type, print, *this);
    always_assert(depth == print.output().get_depth());
    return print.output();
}

fmt::Formatter &ClangPrinter::printType(CoqPrinter &print,
                                        const clang::Type *type, loc::loc loc) {
    if (type)
        return printType(print, *type, loc);
    else
        fatal(print, *this, loc, "unexpected null type in printType");
}

bool isUnalignedFunction(QualType ty) {
    ty = ty.getCanonicalType();
    return ty->isFunctionType() && ty.getQualifiers().hasUnaligned();
}

fmt::Formatter &ClangPrinter::printQualType(CoqPrinter &print,
                                            const QualType &qt, loc::loc loc) {
    if (trace(Trace::Type))
        trace("printQualType", loc::of(qt));
    if (auto p = qt.getTypePtrOrNull()) {
        // MS `__unaligned` lifts the alignment requirement of accesses, which
        // the printed type would drop.
        if (qt.getQualifiers().hasUnaligned()) {
            unsupported(print, *this, loc, "__unaligned qualifier");
            return print.output();
        }
        // Pass qualification on an aligned array alias through its sugar so
        // that printAlignedTypedef can apply it to the elements.
        if (!eraseAlignment && qt.hasLocalQualifiers() && p->isArrayType() &&
            alignedTypedefHead(getContext(), qt)) {
            auto quals = qt.getLocalQualifiers();
            if (auto td = dyn_cast<TypedefType>(p)) {
                PrintType::printer.printTypedefType(td, quals, print, *this);
                return print.output();
            }
            if (auto at = dyn_cast<AttributedType>(p)) {
                PrintType::printer.printAttributedType(at, quals, print, *this);
                return print.output();
            }
            auto under = printedSugarStep(p);
            if (!under.isNull())
                return printQualType(
                    print, getContext().getQualifiedType(under, quals), loc);
        }
        if (qt.isLocalConstQualified()) {
            if (qt.isVolatileQualified()) {
                print.ctor("Qconst_volatile", false);
            } else {
                print.ctor("Qconst", false);
            }
            printType(print, *p, loc);
            print.end_ctor();
        } else {
            if (qt.isLocalVolatileQualified()) {
                print.ctor("Qvolatile", false);
                printType(print, *p, loc);
                print.end_ctor();
            } else {
                printType(print, *p, loc);
            }
        }
        return print.output();
    } else
        fatal(print, *this, loc, "unexpected null type in printQualType");
}

std::optional<uint64_t> typedefAlign(const ASTContext &ctxt,
                                     const TypedefType *type) {
    auto decl = type->getDecl();
    if (!decl || !decl->hasAttr<AlignedAttr>() || type->isDependentType())
        return std::nullopt;
    auto under = decl->getCanonicalDecl()->getUnderlyingType();
    if (under.isNull() || !under->isObjectType())
        return std::nullopt;
    for (const auto *attr : decl->specific_attrs<AlignedAttr>())
        if (attr->isAlignmentDependent())
            return std::nullopt;
    // The attribute, not [getTypeAlign]: a typedef can specify an alignment
    // before its underlying type is complete.
    if (auto align = decl->getMaxAlignment())
        return align;
    return std::nullopt;
}

// The type that [PrintType] prints in place of the sugar type [ty], if [ty]
// is sugar it looks through (other than a typedef): [modelTypeAlign] follows
// the same steps, to find the typedef whose alignment cpp2v prints. Keep it
// in sync with the visitors of [PrintType].
static QualType printedSugarStep(const Type *ty) {
    if (auto t = dyn_cast<ParenType>(ty))
        return t->getInnerType();
#if CLANG_VERSION_MAJOR < 22
    if (auto t = dyn_cast<ElaboratedType>(ty))
        return t->getNamedType();
#endif
    if (auto t = dyn_cast<SubstTemplateTypeParmType>(ty))
        return t->getReplacementType();
    if (auto t = dyn_cast<TemplateSpecializationType>(ty)) {
        if (t->isTypeAlias())
            return t->getAliasedType();
        return t->isSugared() ? t->desugar() : QualType();
    }
    if (auto t = dyn_cast<DecltypeType>(ty))
        return t->isSugared() ? t->desugar() : QualType();
    if (auto t = dyn_cast<UnaryTransformType>(ty))
        return t->isSugared() ? t->desugar() : QualType();
    if (auto t = dyn_cast<TypeOfExprType>(ty))
        return t->isSugared() ? t->desugar() : QualType();
    if (auto t = dyn_cast<MacroQualifiedType>(ty))
        return t->getModifiedType();
    if (auto t = dyn_cast<UsingType>(ty))
#if CLANG_VERSION_MAJOR >= 22
        return t->desugar();
#else
        return t->getUnderlyingType();
#endif
#if CLANG_VERSION_MAJOR >= 22
    if (auto t = dyn_cast<PredefinedSugarType>(ty))
        return t->desugar();
#endif
    if (auto t = dyn_cast<AttributedType>(ty))
        return t->getModifiedType();
    if (auto t = dyn_cast<DeducedType>(ty))
        return t->isDeduced() ? t->getDeducedType() : QualType();
    return QualType();
}

// This follows the steps of the visitors of [PrintType], from the type as
// written. It accepts only the types that it knows, so a type that cpp2v
// prints in another way gives [false].
bool ClangPrinter::printsPlainHead(QualType t) {
    bool qualified = false;
    while (!t.isNull()) {
        // [printQualType] prints <<__unaligned>> as [Tunsupported].
        if (t.getQualifiers().hasUnaligned())
            return false;
        qualified |= t.hasLocalQualifiers();
        auto p = t.getTypePtr();
        if (auto tt = dyn_cast<TypedefType>(p)) {
            auto decl = tt->getDecl();
            if (hasPrintedAttrs(*decl, /*onType*/ true))
                return false;
            t = decl->getCanonicalDecl()->getUnderlyingType();
            continue;
        }
        if (auto at = dyn_cast<AttributedType>(p);
            at && at->getAttrKind() != attr::Aligned &&
            !isNoOpAttr(at->getAttrKind()))
            return false;
        // [Tunderlying] and [Tunary_xform] reduce to the resulting type.
        if (auto ut = dyn_cast<UnaryTransformType>(p);
            ut && !ut->isDependentType()) {
            t = ut->getUnderlyingType();
            continue;
        }
        if (auto next = printedSugarStep(p); !next.isNull()) {
            t = next;
            continue;
        }
        if (isa<ArrayType>(p))
            return !qualified;
        return isa<BuiltinType, PointerType, EnumType, RecordType>(p);
    }
    return false;
}

// The typedef with an alignment attribute at the head of [qt], as printed
// (see [typedefAlign]), with its alignment.
static std::optional<std::pair<const TypedefType *, uint64_t>>
alignedTypedefHead(const ASTContext &ctxt, QualType t) {
    while (!t.isNull()) {
        if (auto tt = dyn_cast<TypedefType>(t.getTypePtr())) {
            if (auto align = typedefAlign(ctxt, tt))
                return std::make_pair(tt, *align);
            t = tt->getDecl()->getCanonicalDecl()->getUnderlyingType();
            continue;
        }
        t = printedSugarStep(t.getTypePtr());
    }
    return std::nullopt;
}

// The type that an aligned typedef prints as, without its alignment: its
// underlying type, without the typedefs at its head.
static const Type *alignedTypedefUnderlying(const TypedefType *tt) {
    return tt->getDecl()
        ->getCanonicalDecl()
        ->getUnderlyingType()
        ->getUnqualifiedDesugaredType();
}

// Whether an aligned typedef with alignment [align], whose underlying type
// prints as [head], prints with [Trealigned]: BRiCk has no alignment for an
// incomplete type, so that the typedef's is always printed.
static bool realignsUnderlying(const ASTContext &ctxt, const Type *head,
                               uint64_t align) {
    return head->isIncompleteType() ||
           align != printedTypeAlign(ctxt, QualType(head, 0));
}

bool realignedTypedefHead(const ASTContext &ctxt, const QualType &qt) {
    auto head = alignedTypedefHead(ctxt, qt);
    return head && realignsUnderlying(
                       ctxt, alignedTypedefUnderlying(head->first), head->second);
}

// The alignments that cpp2v prints below the head of [t] (with [head]) or
// from its head (without): those of the realigned typedefs at the heads of
// its pointees, referents, array elements, member pointees and the parameter
// and return types of its function types, or 0.
static void realignSignature(const ASTContext &ctxt, QualType t, bool head,
                             std::vector<uint64_t> &sig) {
    if (t.isNull())
        return;
    if (!head) {
        auto h = alignedTypedefHead(ctxt, t);
        sig.push_back(h && realignsUnderlying(
                               ctxt, alignedTypedefUnderlying(h->first),
                               h->second)
                          ? h->second
                          : 0);
    }
    if (auto rt = t->getAs<ReferenceType>())
        return realignSignature(ctxt, rt->getPointeeType(), false, sig);
    if (auto pt = t->getAs<PointerType>())
        return realignSignature(ctxt, pt->getPointeeType(), false, sig);
    if (auto mp = t->getAs<MemberPointerType>())
        return realignSignature(ctxt, mp->getPointeeType(), false, sig);
    if (auto at = ctxt.getAsArrayType(t))
        return realignSignature(ctxt, at->getElementType(), false, sig);
    // A function type prints its return type as a value type (see
    // [ClangPrinter::printValueQualType]), without the alignment at its head.
    if (auto ft = t->getAs<FunctionProtoType>()) {
        realignSignature(ctxt, ft->getReturnType(), true, sig);
        for (auto p : ft->getParamTypes())
            realignSignature(ctxt, p, false, sig);
    }
}

// Whether cpp2v prints [t] with a [Trealigned] type from a typedef anywhere
// (see [realignSignature]), including in function types.
static bool mentionsRealigned(const ASTContext &ctxt, QualType t) {
    if (t.isNull())
        return false;
    if (realignedTypedefHead(ctxt, t))
        return true;
    if (auto rt = t->getAs<ReferenceType>())
        return mentionsRealigned(ctxt, rt->getPointeeType());
    if (auto pt = t->getAs<PointerType>())
        return mentionsRealigned(ctxt, pt->getPointeeType());
    if (auto mp = t->getAs<MemberPointerType>())
        return mentionsRealigned(ctxt, mp->getPointeeType());
    if (auto at = ctxt.getAsArrayType(t))
        return mentionsRealigned(ctxt, at->getElementType());
    if (auto ft = t->getAs<FunctionProtoType>()) {
        if (mentionsRealigned(ctxt, ft->getReturnType()))
            return true;
        for (auto p : ft->getParamTypes())
            if (mentionsRealigned(ctxt, p))
                return true;
    }
    return false;
}

bool realignedDiffer(const ASTContext &ctxt, QualType a, QualType b,
                     bool head) {
    std::vector<uint64_t> sa, sb;
    realignSignature(ctxt, a, head, sa);
    realignSignature(ctxt, b, head, sb);
    return sa != sb;
}

fmt::Formatter &ClangPrinter::printValueQualType(CoqPrinter &print,
                                                 const QualType &qt,
                                                 loc::loc loc) {
    auto head = alignedTypedefHead(getContext(), qt);
    if (!head)
        return printQualType(print, qt, loc);
    auto canon = qt.getCanonicalType();
    const bool is_const = canon.isConstQualified();
    const bool is_volatile = canon.isVolatileQualified();
    if (is_const || is_volatile)
        print.ctor(is_const ? (is_volatile ? "Qconst_volatile" : "Qconst")
                            : "Qvolatile",
                   false);
    printType(print, alignedTypedefUnderlying(head->first), loc);
    if (is_const || is_volatile)
        print.end_ctor();
    return print.output();
}

// [printedTypeAlign] with [printed], and [modelTypeAlign] without.
static uint64_t typeAlign(const ASTContext &ctxt, const QualType &qt,
                          bool printed) {
    // A typedef with an alignment attribute, as printed (see [typedefAlign]),
    // in the element type.
    for (QualType t = qt; !t.isNull();) {
        if (auto array = dyn_cast<ArrayType>(t.getTypePtr())) {
            t = array->getElementType();
            continue;
        }
        if (auto tt = dyn_cast<TypedefType>(t.getTypePtr())) {
            auto under = tt->getDecl()->getCanonicalDecl()->getUnderlyingType();
            if (auto align = typedefAlign(ctxt, tt);
                align && (printed || under.getCanonicalType()->isScalarType()))
                return *align;
            t = tt->getDecl()->getCanonicalDecl()->getUnderlyingType();
            continue;
        }
        t = printedSugarStep(t.getTypePtr());
    }
    auto ty = qt.getCanonicalType();
    if (auto array = ctxt.getAsArrayType(ty))
        ty = ctxt.getBaseElementType(array).getCanonicalType();
    if (ty->isReferenceType())
        ty = ctxt.VoidPtrTy;
    if (auto et = ty->getAs<EnumType>()) {
        auto ut = et->getDecl()->getIntegerType();
        if (!ut.isNull())
            ty = ut.getCanonicalType();
    }
    // [UNSAFE_align_is_size_int], [align_is_size_char] and
    // [align_is_size_ptr] equate the alignment of integers, characters
    // and pointers with their size, which some targets (e.g. i386 for
    // <<long long>>) do not. BRiCk sizes [Tlong] with the size of <<long>> on
    // the target, so [getTypeSize] is right for it.
    // Only types BRiCk prints as [Tnum], [Tchar_] or [Tptr] (not, e.g.,
    // [_BitInt], which it does not support).
    if ((ty->isBuiltinType() && ty->isIntegerType()) || ty->isPointerType())
        return ctxt.getTypeSize(ty);
    return ctxt.getTypeAlign(ty);
}

uint64_t modelTypeAlign(const ASTContext &ctxt, const QualType &qt) {
    return typeAlign(ctxt, qt, false);
}

uint64_t printedTypeAlign(const ASTContext &ctxt, const QualType &qt) {
    return typeAlign(ctxt, qt, true);
}

// Whether [pred] holds for the type [t], as Clang sees it or as cpp2v prints
// it, without the typedefs and the other sugar at its head. For a typedef with
// several declarations, cpp2v prints the underlying type of the first one, and
// Clang can use another one.
static bool seenOrPrinted(QualType t, llvm::function_ref<bool(QualType)> pred) {
    if (pred(t))
        return true;
    for (;;) {
        auto tt = dyn_cast<TypedefType>(t.getTypePtr());
        auto next = tt ? tt->getDecl()->getCanonicalDecl()->getUnderlyingType()
                       : printedSugarStep(t.getTypePtr());
        if (next.isNull())
            return pred(t);
        t = next;
    }
}

// Whether [t] is a reference to a type that BRiCk or Clang aligns less than
// Clang aligns its canonical type.
static bool underAlignedReference(const ASTContext &ctxt, QualType t) {
    return seenOrPrinted(t, [&](QualType t) {
        auto rt = t->getAs<ReferenceType>();
        if (!rt)
            return false;
        const auto obj = rt->getPointeeType();
        if (obj->isDependentType() || obj->isUndeducedType() ||
            obj->isPlaceholderType() || !obj->isObjectType())
            return false;
        const auto elem = ctxt.getBaseElementType(obj);
        // The natural alignment of an incomplete type is not known here.
        if (elem->isIncompleteType())
            return realignedDiffer(ctxt, obj, obj.getCanonicalType(), false);
        return std::min<uint64_t>(printedTypeAlign(ctxt, obj),
                                  ctxt.getTypeAlign(obj)) <
               ctxt.getTypeAlign(elem.getCanonicalType());
    });
}

bool hasUnderAlignedReference(const ASTContext &ctxt, QualType t) {
    if (t.isNull())
        return false;
    return seenOrPrinted(t, [&](QualType t) {
        if (auto pt = t->getAs<PointerType>())
            return hasUnderAlignedReference(ctxt, pt->getPointeeType());
        if (auto mp = t->getAs<MemberPointerType>())
            return hasUnderAlignedReference(ctxt, mp->getPointeeType());
        auto ft = t->getAs<FunctionType>();
        if (!ft)
            return false;
        if (underAlignedReference(ctxt, ft->getReturnType()))
            return true;
        auto proto = dyn_cast<FunctionProtoType>(ft);
        return proto && llvm::any_of(proto->param_types(), [&](QualType p) {
                   return underAlignedReference(ctxt, p);
               });
    });
}

bool hasUnderAlignedReference(const ASTContext &ctxt, const FunctionDecl &fd) {
    return llvm::any_of(fd.redecls(), [&](const FunctionDecl *decl) {
        return hasUnderAlignedReference(ctxt, decl->getType()) ||
               llvm::any_of(decl->parameters(), [&](const ParmVarDecl *p) {
                   return underAlignedReference(ctxt, p->getType());
               });
    });
}

fmt::Formatter &ClangPrinter::printVarType(CoqPrinter &print,
                                           const VarDecl &decl) {
    const auto &ctxt = getContext();
    const auto ty = decl.getType();
    // BRiCk trusts the type of a variable that this unit sees, so with its
    // alignment ([init_validR]). Refuse the variables where the declared type
    // can disagree with the object that the program uses.
    if (decl.hasGlobalStorage() && !ty->isDependentType()) {
        // Every Itanium-mangled C++ name starts with <<_Z>> (a reserved
        // identifier), so a C-linkage variable named like that can be
        // another variable of this unit under its mangled name.
        if (decl.isExternC() && decl.getIdentifier() &&
            decl.getName().starts_with("_Z")) {
            guard::ctor _(print, "Tunsupported", false);
            print.str("C-linkage variable named in the C++ mangling namespace");
            return print.output();
        }
        // A loader can map a segment at the page alignment only (for
        // example, Linux before 5.10 for position-independent executables).
        if (ctxt.toCharUnitsFromBits(ctxt.toBits(ctxt.getDeclAlign(&decl)))
                .getQuantity() > 4096) {
            guard::ctor _(print, "Tunsupported", false);
            print.str("variable aligned above the page size");
            return print.output();
        }
    }
    if (!ty->isDependentType() && !ty->isReferenceType()) {
        const auto canon = ty.getCanonicalType();
        auto elem = canon;
        if (auto array = ctxt.getAsArrayType(elem))
            elem = ctxt.getBaseElementType(array).getCanonicalType();
        // A redeclaration can lower the alignment (with a GNU <<aligned>>
        // attribute); the object then has the lowest one.
        auto align = ctxt.toBits(ctxt.getDeclAlign(&decl));
        for (const auto *rd : decl.redecls())
            align = std::min<uint64_t>(align, ctxt.toBits(ctxt.getDeclAlign(rd)));
        if (!elem->isIncompleteType() && align < modelTypeAlign(ctxt, ty)) {
            // [printRealignedQualType] handles scalars and constant arrays.
            if (elem->isScalarType() && !canon->isIncompleteType() &&
                !canon->isVariablyModifiedType())
                return printRealignedQualType(
                    print, ty, ctxt.toCharUnitsFromBits(align).getQuantity(),
                    loc::of(decl));
            // BRiCk would type the object at its natural alignment.
            guard::ctor _(print, "Tunsupported", false);
            print.str("under-aligned variable");
            return print.output();
        }
    }
    return printQualType(print, ty, loc::of(decl));
}

// Whether [d] has an <<aligned>> attribute with an alignment lower than [align],
// or one that depends on a template parameter.
static bool hasLowerAttr(const Decl *d, uint64_t align) {
    auto attrs = d->specific_attrs<AlignedAttr>();
    if (attrs.empty())
        return false;
    return llvm::any_of(attrs,
                        [](auto *attr) {
                            return attr->isAlignmentDependent();
                        }) ||
           d->getMaxAlignment() < align;
}

// Whether a typedef at the head of [t] satisfies [hasLowerAttr].
static bool hasLowerTypedefHead(const ASTContext &ctxt, QualType t,
                                uint64_t align) {
    while (true) {
        if (auto *tt = dyn_cast<TypedefType>(t.getTypePtr());
            tt && hasLowerAttr(tt->getDecl(), align))
            return true;
        auto next = t.getSingleStepDesugaredType(ctxt);
        if (next == t)
            return false;
        t = next;
    }
}

// Whether [t] names an array with elements of the type [elem] and an alignment
// lower than [align]: [t] is such an array, or gives access to one (through
// pointers, references, arrays, or the return type of a function). An array type
// that depends on a template parameter can have elements of each type.
static bool namesLowerArray(const ASTContext &ctxt, QualType t, QualType elem,
                            uint64_t align) {
    while (!t.isNull()) {
        if (auto *array = ctxt.getAsArrayType(t)) {
            if (t->isDependentType()
                    ? hasLowerTypedefHead(ctxt, t, align) ||
                          hasLowerTypedefHead(ctxt, array->getElementType(),
                                              align)
                    : ctxt.hasSameUnqualifiedType(
                          ctxt.getBaseElementType(array), elem) &&
                          ctxt.getTypeAlign(t) < align)
                return true;
            t = array->getElementType();
        } else if (auto *ft = t->getAs<FunctionType>()) {
            t = ft->getReturnType();
        } else {
            // Null for a type without a pointee.
            t = t->getPointeeType();
        }
    }
    return false;
}

// The declaration of the template that [d] is an instance of, or null.
static const ValueDecl *templatePattern(const ValueDecl *d) {
    const ValueDecl *pattern = nullptr;
    if (auto *fd = dyn_cast<FunctionDecl>(d))
        pattern = fd->getTemplateInstantiationPattern(/*ForDefinition=*/false);
    else if (auto *vd = dyn_cast<VarDecl>(d))
        pattern = vd->getTemplateInstantiationPattern();
    // The pattern of the variable of a variable template is that variable itself.
    if (pattern && pattern->getCanonicalDecl() == d->getCanonicalDecl())
        return nullptr;
    return pattern;
}

// Whether an expression in [s], or a declaration of a name that it uses, has a
// type that satisfies [namesLowerArray].
static bool usesLowerArray(const ASTContext &ctxt, const Stmt *s, QualType elem,
                           uint64_t align) {
    if (!s)
        return false;
    // The array that the loop copies is under an [OpaqueValueExpr], which has no
    // children.
    if (auto *loop = dyn_cast<ArrayInitLoopExpr>(s))
        return usesLowerArray(ctxt, loop->getCommonExpr()->getSourceExpr(),
                              elem, align);
    if (auto *e = dyn_cast<Expr>(s);
        e && namesLowerArray(ctxt, e->getType(), elem, align))
        return true;
    const ValueDecl *used = nullptr;
    if (auto *ref = dyn_cast<DeclRefExpr>(s))
        used = ref->getDecl();
    else if (auto *member = dyn_cast<MemberExpr>(s))
        used = member->getMemberDecl();
    // The declarations of the entity, and those of its template: the type of an
    // instance is that of one of them.
    for (; used; used = templatePattern(used))
        for (const auto *d : used->redecls()) {
            const auto *vd = dyn_cast<ValueDecl>(d);
            if (!vd)
                continue;
            if (namesLowerArray(ctxt, vd->getType(), elem, align))
                return true;
            // An attribute in the declarator, as in
            // <<int (__attribute__((aligned(1))) *q)[1];>>, is an attribute of
            // [q] in Clang, and of the array type in GCC.
            if (hasLowerAttr(vd, align) &&
                namesLowerArray(ctxt, vd->getType(), elem, UINT64_MAX))
                return true;
        }
    return llvm::any_of(s->children(), [&](const Stmt *child) {
        return usesLowerArray(ctxt, child, elem, align);
    });
}

bool ClangPrinter::underAlignedBinding(const DecompositionDecl &decl) {
    const auto &ctxt = getContext();
    const auto ty = decl.getType();
    const auto *init = decl.getInit();
    // As in [printVarType]. A reference does not allocate an object here.
    if (ty->isDependentType() || ty->isReferenceType() || !init)
        return false;
    // In a template, the alignment can depend on a parameter. cpp2v also prints
    // the instances, where it does not.
    if (llvm::any_of(decl.specific_attrs<AlignedAttr>(), [](auto *attr) {
            return attr->isAlignmentDependent();
        }))
        return false;
    // The highest alignment that the AST gives the object. [Ddecompose] has no
    // type: its rule uses that of the initializer, which can name another typedef
    // than the type of [decl]. The first element of an array has the address of the array.
    // A typedef can raise the alignment of the elements, below a typedef of the
    // array that lowers it.
    uint64_t model = 0;
    for (auto t : {ty, init->getType()}) {
        while (!t->isDependentType() && !t->isIncompleteType()) {
            model = std::max({model, modelTypeAlign(ctxt, t),
                              printedTypeAlign(ctxt, t)});
            const auto *array = ctxt.getAsArrayType(t);
            if (!array)
                break;
            t = array->getElementType();
        }
    }
    // The alignment as for [__alignof__]: without it, [getDeclAlign] raises the
    // alignment of an array of 16 bytes or more, which GCC does not always do. A
    // structured binding declaration cannot be redeclared.
    if (ctxt.toBits(ctxt.getDeclAlign(&decl, /*ForAlignof=*/true)) < model)
        return true;
    // GCC can ignore a typedef that raises the alignment: it deduces a class type
    // without the alignment of a typedef. This is a precaution: the rules do not
    // use the bindings of such an object.
    if (ctxt.getTypeAlign(ty.getCanonicalType()) < model)
        return true;
    // For an array, GCC can deduce a type with a typedef that is not in the type
    // of the initializer in Clang. For example, GCC gives a conditional
    // expression the type of its second operand, and Clang a common type, without
    // a typedef that only one arm has. With
    // <<typedef int I1 __attribute__((aligned(1)));>> and
    // <<I1 a[3]; int b[3];>>, GCC allocates the object of
    // <<auto [x, y, z] = c ? a : b;>> at the alignment 1. GCC also ignores a
    // <<reinterpret_cast>> between two such types, and uses a typedef that is
    // only in another declaration of a function or of its template. Thus, refuse an initializer that
    // uses an array type of this kind anywhere.
    const auto *array = ctxt.getAsArrayType(ty);
    return array &&
           usesLowerArray(ctxt, init, ctxt.getBaseElementType(array), model);
}

fmt::Formatter &ClangPrinter::printRealignedQualType(CoqPrinter &print,
                                                     const QualType &qt,
                                                     uint64_t align,
                                                     loc::loc loc) {
    if (trace(Trace::Type))
        trace("printRealignedQualType", loc::of(qt));
    const auto canon = qt.getCanonicalType();
    // This moves qualifiers of the array type to its element type.
    if (auto array = getContext().getAsConstantArrayType(qt)) {
        print.ctor("Tarray", false);
        printRealignedQualType(print, array->getElementType(), align, loc);
        print.output() << fmt::nbsp << array->getSize().getLimitedValue();
        return print.end_ctor();
    }
    const bool is_const = canon.isConstQualified();
    const bool is_volatile = canon.isVolatileQualified();
    if (is_const || is_volatile)
        print.ctor(is_const ? (is_volatile ? "Qconst_volatile" : "Qconst")
                            : "Qvolatile",
                   false);
    print.ctor("Trealigned", false);
    print.output() << align << fmt::nbsp;
    // The type without the typedefs at its head. The types under it, such as the
    // pointee of a pointer, keep their alignments.
    auto head = alignedTypedefHead(getContext(), qt);
    printType(print,
              head ? alignedTypedefUnderlying(head->first)
                   : qt->getUnqualifiedDesugaredType(),
              loc);
    print.end_ctor();
    if (is_const || is_volatile)
        print.end_ctor();
    return print.output();
}

fmt::Formatter &ClangPrinter::printQualTypeOption(CoqPrinter &print,
                                                  const QualType &qt,
                                                  loc::loc loc) {
    auto t = qt.getTypePtrOrNull();
    if (t == nullptr || t->isDependentType()) {
        return print.none();
    } else {
        print.some();
        printQualType(print, qt, loc);
        return print.end_ctor();
    }
}

fmt::Formatter &ClangPrinter::printQualifier(CoqPrinter &print,
                                             const QualType &qt) const {
    return printQualifier(print, qt.isConstQualified(),
                          qt.isVolatileQualified());
}

fmt::Formatter &ClangPrinter::printQualifier(CoqPrinter &print, bool is_const,
                                             bool is_volatile) const {
    if (is_const) {
        if (is_volatile) {
            return print.output() << "QCV";
        } else {
            return print.output() << "QC";
        }
    } else {
        if (is_volatile) {
            return print.output() << "QV";
        } else {
            return print.output() << "QM";
        }
    }
}
