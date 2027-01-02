/*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#pragma once
#include "Location.hpp"
#include "Logging.hpp"
#include "Trace.hpp"
#include <clang/AST/CurrentSourceLocExprScope.h>
#include <clang/Basic/AttrKinds.h>
#include <clang/Basic/Diagnostic.h>
#include <clang/Basic/Version.inc>
#include <llvm/ADT/ArrayRef.h>
#include <llvm/ADT/SmallPtrSet.h>
#include <optional>
#include <string>
#include <vector>

namespace clang {
class Attr;
class TypedefType;
class Decl;
class DecompositionDecl;
class Stmt;
class Expr;
class NamedDecl;
class QualType;
class FunctionDecl;
enum OverloadedOperatorKind : int;
class TranslationUnitDecl;
class ParmVarDecl;
class VarDecl;
class Type;
class BuiltinType;
class DecltypeType;
class ASTContext;
class MangleContext;
class ValueDecl;
class SourceRange;
class CompilerInstance;
class Sema;
class TypeDecl;
class FieldDecl;
class RecordDecl;
class DeclContext;
class TemplateDecl;
class TemplateTypeParmDecl;
class TemplateParameterList;
class TemplateArgument;
class TemplateArgumentLoc;
class TemplateArgumentList;
class NestedNameSpecifier;
class DeclarationName;
class IdentifierInfo;
class Qualifiers;
} // namespace clang

namespace fmt {
class Formatter;
}

// TODO: The following are misplaced
/*
A reference to a `T` that is less error-prone than `T&`.

Example: To safely call a function `const DeclContext& f()`, one must
wite `auto& ctx = f();` rather than `auto ctx = f();`. The latter
results in a declaration context `ctx` which _does not_ satisfy clang's
invariants and readily leads to segmentation violations and other bad
symptoms. Returning `ref<const DeclContext>` avoids this foot gun.
*/
template <typename T> class ref final {
private:
    T &ref_;
    ref() = delete;

public:
    explicit ref(T &r) : ref_{r} {}

    operator T &() const { return ref_; }

    using type = typename std::remove_reference<T>::type;
    type *operator->() const { return &ref_; }
};
template <typename T> explicit ref(T &) -> ref<T>;

/*
C++23 permits attributes in a closure to decorate its operator().
To avoid a compiler warning, we instead use gcc's attribute syntax.
Attribution: https://stackoverflow.com/a/70991613
*/
#define NORETURN __attribute__((__noreturn__))
#define NODISCARD __attribute__((__warn_unused_result__))

class CoqPrinter;
struct OpaqueNames;

bool is_dependent(const clang::Expr *);

// The alignment, in bits, at which BRiCk can model an object of type [qt].
// An array has the alignment of its element type, an enumeration that of its
// underlying type, a reference is a pointer-sized cell, and integers,
// characters and pointers are aligned to their size. An aligned typedef of a
// scalar type has the alignment of the typedef. BRiCk has no access rules
// for a [Trealigned] object of another type, so an aligned typedef of
// another type has the alignment of its underlying type here: the checks
// that compare Clang's alignment with this one then report the uses of such
// an object that are not safe.
uint64_t modelTypeAlign(const clang::ASTContext &ctxt,
                        const clang::QualType &qt);

// The alignment, in bits, that BRiCk's [align_of] gives the type cpp2v
// prints for [qt]. It differs from [modelTypeAlign] only for an aligned
// typedef that is not of a scalar type, which has the alignment of the
// typedef here.
uint64_t printedTypeAlign(const clang::ASTContext &ctxt,
                          const clang::QualType &qt);

// The alignment, in bits, that cpp2v prints for typedef [type], if any: that
// of a typedef of a non-dependent object type with an alignment attribute.
// The declaration of the typedef and each use of it print the same type:
// [Trealigned] of the underlying type when the alignment differs from
// BRiCk's for that type (see [printedTypeAlign]) or that type is incomplete,
// and the underlying type otherwise.
std::optional<uint64_t> typedefAlign(const clang::ASTContext &ctxt,
                                     const clang::TypedefType *type);

// Whether cpp2v prints [qt] as [Trealigned] at its head: a typedef with an
// alignment attribute that differs from BRiCk's for its underlying type.
bool realignedTypedefHead(const clang::ASTContext &ctxt,
                          const clang::QualType &qt);

// Whether cpp2v prints different alignments in [a] and [b], two types that
// Clang considers the same: below their heads with [head], or from them.
bool realignedDiffer(const clang::ASTContext &ctxt, clang::QualType a,
                     clang::QualType b, bool head);

// Whether the function type [t], or the type of a pointer to a function, has a
// parameter or a result that is a reference to a type with less than its natural
// alignment, such as <<const I1 &>> with
// <<typedef int I1 __attribute__((aligned(1)))>>. Clang generates the code of a
// function and of a call from the canonical function type, which has no
// typedefs. So it assumes the natural alignment of <<int>> for the reference,
// where BRiCk only knows the alignment of [I1]. GCC does not assume it. cpp2v
// supports no such function and no use of one.
//
// A pointer to a function can lose such a type, as in <<(b ? f : g)(i)>> where
// only [f] has it, or as an argument of a template. cpp2v supports a call through
// it. This is sound: Clang and cpp2v then both use the natural alignment for the
// arguments and the result of the call.
bool hasUnderAlignedReference(const clang::ASTContext &ctxt, clang::QualType t);
// Whether a declaration of [fd] has such a type, or such a parameter: for an
// instance of a template, the types of the parameters can be those of the
// definition, which can use another typedef than the type of the function.
bool hasUnderAlignedReference(const clang::ASTContext &ctxt,
                              const clang::FunctionDecl &fd);

// Whether [ty] is a function type with the Microsoft qualifier [__unaligned].
// cpp2v does not print it as a function type, so a pointer to such a member is
// not supported: BRiCk computes its size from the member type
// ([abi.is_member_function]).
bool isUnalignedFunction(clang::QualType ty);

// The alignment, in bytes, of a field that cpp2v prints with a [Trealigned]
// type, if [field] is one.
std::optional<uint64_t> realignedFieldAlign(const clang::ASTContext &ctxt,
                                            const clang::FieldDecl &field);

// Whether the complete class [decl] is a [Gstruct] or a [Gunion] in BRiCk,
// and not an opaque or unsupported record.
bool printsRecordBody(const clang::ASTContext &ctxt,
                      const clang::CXXRecordDecl &decl);

class ClangPrinter {
private:
    const clang::CompilerInstance *compiler_;
    clang::ASTContext *context_;
    clang::MangleContext *mangleContext_;
    const Trace::Mask trace_;
    const clang::Decl *decl_{nullptr};
    const bool comment_{false};
    const bool typedefs_;
    clang::CurrentSourceLocExprScope sourceLocExprScope_;

    ClangPrinter(const ClangPrinter &from, const clang::Decl *decl)
        : compiler_(from.compiler_), context_(from.context_),
          mangleContext_(from.mangleContext_), trace_(from.trace_), decl_{decl},
          comment_{from.comment_}, typedefs_{from.typedefs_},
          eraseAlignment{from.eraseAlignment} {}

public:
    // An under-aligned object (a field of a packed record, or an element of
    // one) is accessed at its [Trealigned] type by an lvalue-to-rvalue
    // conversion, a postfix increment or decrement, an assignment, compound
    // assignment or prefix increment or decrement whose result is discarded
    // or read by such a conversion, a subscript, or the address-of operator.
    // The printer for such a context records the access it allows, or the
    // discarded expression. Elsewhere (e.g. when binding a reference) Clang
    // uses the object at its naturally aligned type, which cpp2v prints as a
    // checked no-op cast to that type: its rule asks the prover to show that
    // the object is naturally aligned, as Clang assumes.
    const clang::Expr *realignedAccess{nullptr};
    const clang::Expr *discardedExpr{nullptr};
    // Whether [e] is a prvalue that initializes an object of class type. In the
    // pattern of a template, the operand of <<return x;>> can be [x] itself,
    // without an initialization.
    static bool initializesClass(const clang::Expr *e);

    // The variable [x], if [init] is the initialization of a returned object
    // by <<return x;>>, or of an exception object by <<throw x;>>, that can be
    // omitted because [x] is constructed directly in that object
    // ([class.copy.elision]/1.1 and /1.2); [nullptr] otherwise. For <<throw>>,
    // the caller must also check the scope of [x].
    //
    // The operand must be the name of a non-volatile automatic variable of the
    // same class type (ignoring cv-qualification) that is not a function
    // parameter or the variable of a handler. Clang holds the operand converted
    // to the class. This function removes the conversion, which can use any
    // constructor and also conversion functions:
    // - A copy or move constructor.
    // - An instance of a constructor template. This is not a copy or move
    //   constructor ([class.copy.ctor]).
    // - For a class with only the copy constructor [C(C &)], as
    //   [std::auto_ptr], a constructor from another class [D], and the
    //   conversion from [x] to [D].
    // The operands [{x}] and [C(x)] are not names: their initialization is
    // never omitted.
    const clang::VarDecl *elidableVariable(const clang::Expr *init) const;

    // The try-block of the innermost <<try>> statement that encloses the
    // statement or expression being printed, in the function being printed
    // (see [PrintExpr::elidable_thrown]).
    const clang::Stmt *innermostTryBlock{nullptr};
    // The address of an under-aligned object that a pointer cast converts:
    // the cast's rule checks the alignment of the target type, so the
    // address keeps its [Trealigned] pointee type (see [VisitUnaryOperator]).
    const clang::Expr *realignedAddr{nullptr};
    // The initializer of an under-aligned array field (an initializer list,
    // an implicit value initialization or an array copy loop), and the
    // field's alignment: its type is printed with [Trealigned] elements, so
    // that BRiCk's array initialization rules see the field's element type.
    const clang::Expr *realignedInit{nullptr};
    uint64_t realignedInitAlign{0};

    // A temporary under a no-op cast to a reference type, which is explicit or
    // converts to a reference with another alignment (see [printExprAt]). The
    // cast checks the alignment of the temporary, which needs no other check.
    const clang::Expr *convertedTemp{nullptr};

    // A temporary that binds to a reference to an under-aligned scalar type.
    // GCC allocates it at that type.
    const clang::Expr *underAlignedTemp{nullptr};

    // The name of a function that is called directly. The call converts its
    // arguments to the type that cpp2v prints for the function, and the result
    // to the type in the declaration that the call sees.
    const clang::Expr *directCallee{nullptr};

    // The class and array prvalues that initialize an object which the program
    // has, with the natural alignment. For example, with
    // <<typedef S U __attribute__((aligned(1)))>>:
    //
    //   S s = U{7};  // The object is [s], so <<U{7}>> is here.
    //   U{7};        // The compiler makes an object: alignment of [U].
    //   byS(U{7});   // Argument: it can have the alignment of [U].
    //
    // [PrintExpr::Visit] refuses a prvalue of an under-aligned type that is not
    // here.
    llvm::SmallPtrSet<const clang::Expr *, 8> placedPrvalues;

    // Adds [e], which initializes an object of type [object], to
    // [placedPrvalues], if [object] has the natural alignment. The caller
    // restores the set.
    void placePrvalue(const clang::Expr *e, const clang::QualType &object);

    // The variable whose initializer is being printed, if any (also the hidden
    // variable of a structured binding). Clang shares the nodes of a nested
    // default member initializer between its uses, and each use can change
    // the declaration that extends a temporary in them: the declaration says
    // what destroys the temporary only if it is this one. See
    // [InitializedVar].
    const clang::VarDecl *initializedVar{nullptr};

    // The uses of default member initializers in the initializer of
    // [initializedVar] whose temporaries that variable extends. The initializer
    // can have other uses that share the nodes. For example, with
    // <<struct D { const int &r = 5; }; struct N { D d{}; };>>:
    //
    //   static Arg t{N{}, g(N{})}; // The first <<N{}>> binds to a reference
    //                              // member of [t], so its <<d{}>> is here.
    //
    // The argument of <<g>> does not live as long as [t], so its <<d{}>> is not
    // here. [PrintExpr::VisitCXXDefaultInitExpr] clears [initializedVar] there.
    llvm::SmallPtrSet<const clang::Expr *, 8> extendedDefaultInits;

    // Sets the two fields above while the initializer [init] of [var] is
    // printed.
    class InitializedVar {
        ClangPrinter &cprint;
        const clang::VarDecl *var;
        llvm::SmallPtrSet<const clang::Expr *, 8> inits;

    public:
        InitializedVar(ClangPrinter &cprint, const clang::VarDecl &var,
                       const clang::Expr *init);
        ~InitializedVar();
        InitializedVar(const InitializedVar &) = delete;
        InitializedVar &operator=(const InitializedVar &) = delete;
    };

    // The initializer that [PrintExpr::Visit] prints under [Eoverlapping_init]
    // (see [overlappingInit]).
    const clang::Expr *markedInit{nullptr};

    // The initializer of an object that can share its storage: a base class
    // subobject, a <<[[no_unique_address]]>> member, or the object of a delegating
    // constructor, which can be a base class subobject.
    enum class OverlappingInit {
        Direct,     // of a base or a member, in the list of a constructor
        Copy,       // of a base or a member, in an aggregate, or a default
                    // member initializer
        Delegating, // of the object, in the list of a constructor
    };

    // The part of [e] that needs [Eoverlapping_init], or null: a prvalue for
    // which Clang and GCC 12 to 15 can make different copies of the class (CWG
    // 2403).
    const clang::Expr *overlappingInit(const clang::Expr *e,
                                       OverlappingInit kind);

    // Set while printing a name: C++ identifies types that differ only in
    // the alignment of a typedef (<<X32*>> and <<int*>>), so names print
    // them without [Trealigned].
    bool eraseAlignment{false};

    // Prints [e], the initializer of the member [field], which is only
    // [align]-aligned when [align] is set and the member is an array.
    fmt::Formatter &printFieldInit(CoqPrinter &print, const clang::Expr *e,
                                   const clang::FieldDecl &field,
                                   std::optional<uint64_t> align);

public:
    // Silence some warnings until we can improve our diagnostics
    static inline constexpr bool warn_well_known = false;

    // Make `--trace` output more verbose
    static inline constexpr bool debug = false;

    ClangPrinter(clang::CompilerInstance *compiler, clang::ASTContext *context,
                 Trace::Mask trace, bool comment, bool typdefs = false);

    /*
      This declaration provides context for resolving template
      argument names and for diagnostics (e.g., an approximate
      source location for type-related warnings).
      */
    ClangPrinter withDecl(const clang::Decl *decl) const;

#if CLANG_VERSION_MAJOR >= 22
    using NestedNameSpecifierArg = clang::NestedNameSpecifier;
#else
    using NestedNameSpecifierArg = const clang::NestedNameSpecifier *;
#endif

private:
    const clang::Decl *getDecl() const;

    fmt::Formatter &printNestedName(CoqPrinter &, NestedNameSpecifierArg,
                                    loc::loc);

public:
    /// The function being printed (see [withDecl]), if any: the enclosing
    /// function of the statements of its body.
    const clang::FunctionDecl *getFunction() const;

    clang::ASTContext &getContext() { return *context_; }

    const clang::CompilerInstance &getCompiler() { return *compiler_; }

    clang::MangleContext &getMangleContext() { return *mangleContext_; }

    bool printTypedefs() const { return typedefs_; }

    clang::CurrentSourceLocExprScope &sourceLocExprScope() {
        return sourceLocExprScope_;
    }

    std::optional<std::pair<const clang::CXXRecordDecl *, clang::Qualifiers>>
    getLambdaClass() const;

    // Helpers for diagnostics
    llvm::raw_ostream &debug_dump(loc::loc);
    llvm::raw_ostream &error_prefix(llvm::raw_ostream &, loc::loc);

    std::string sourceLocation(const clang::SourceLocation) const;
    std::string sourceRange(const clang::SourceRange sr) const;

    // Helpers for `--trace`
    bool trace(Trace::Mask m) const { return trace_ & m; }
    llvm::raw_ostream &trace(llvm::StringRef whence, loc::loc);

    // Operators

    fmt::Formatter &printOverloadableOperator(CoqPrinter &,
                                              clang::OverloadedOperatorKind,
                                              loc::loc);

    // Names

    fmt::Formatter &printNameComment(CoqPrinter &, const clang::Decl &);

    // TODO: eliminate [printNameAsKey]
    fmt::Formatter &printNameAsKey(CoqPrinter &, const clang::Decl &); // : bs
    fmt::Formatter &printNameAsKey(CoqPrinter &, const clang::Decl *, loc::loc);

    fmt::Formatter &printName(CoqPrinter &, const clang::Decl &,
                              bool full = true); // name
    fmt::Formatter &printName(CoqPrinter &, const clang::Decl *, loc::loc,
                              bool full = true);
    fmt::Formatter &printUnresolvedName(
        CoqPrinter &, NestedNameSpecifierArg /* optional */,
        const clang::DeclarationName &,
        llvm::ArrayRef<clang::TemplateArgumentLoc> /* optional */, loc::loc);
    fmt::Formatter &
    printUnresolvedName(CoqPrinter &, NestedNameSpecifierArg /* optional */,
                        const clang::DeclarationName &,
                        llvm::ArrayRef<clang::TemplateArgument> /* optional */,
                        loc::loc);

    fmt::Formatter &printUnresolvedName(CoqPrinter &,
                                        NestedNameSpecifierArg /* optional */,
                                        const clang::DeclarationName &,
                                        loc::loc);

    // TODO: Can we drop these?
    fmt::Formatter &printUnsupportedName(CoqPrinter &, llvm::StringRef); // name

    fmt::Formatter &printDtorName(CoqPrinter &,
                                  const clang::CXXRecordDecl &); // name

    fmt::Formatter &printUnqualifiedName(CoqPrinter &,
                                         const clang::NamedDecl &); // : ident
    fmt::Formatter &printUnqualifiedName(CoqPrinter &, const clang::NamedDecl *,
                                         loc::loc);

    fmt::Formatter &printFieldName(CoqPrinter &, const clang::FieldDecl &,
                                   loc::loc);

    // Print the (string) name of the closure field capturing [var] in
    // [lambda]. Elements of a captured pack all share one spelling, so
    // repeated spellings get a "...N" suffix, as in [printParamName].
    fmt::Formatter &printCaptureVarName(CoqPrinter &,
                                        const clang::CXXRecordDecl &lambda,
                                        const clang::ValueDecl &var);

    // Print one Rocq [temp_param].
    fmt::Formatter &printTemplateParam(CoqPrinter &,
                                       const clang::NamedDecl *,
                                       loc::loc);

    // Print a Rocq [list (temp_param * option temp_arg)].
    fmt::Formatter &printTemplateParams(CoqPrinter &,
                                        llvm::ArrayRef<clang::NamedDecl *>,
                                        loc::loc);

    // Print all template parameters in scope for a declaration as a Rocq
    // [list (temp_param * option temp_arg)]. For example, with
    // ```
    // template<typename T> struct s {
    //   template<typename U> void f(T, U);
    // };
    // ```
    // emits roughly `<T>` for `s` and `<T,U>` for `s::f`.
    fmt::Formatter &printTemplateParamsForDecl(CoqPrinter &,
                                               const clang::Decl &);

    // Print one Rocq [temp_arg].
    fmt::Formatter &printTemplateArg(CoqPrinter &,
                                     const clang::TemplateArgument &,
                                     loc::loc);
    fmt::Formatter &printTemplateArg(CoqPrinter &,
                                     const clang::NamedDecl *,
                                     loc::loc);

    // Print a Rocq [list temp_arg].
    fmt::Formatter &printTemplateArgList(CoqPrinter &,
                                         const clang::TemplateArgumentList &,
                                         loc::loc);
    fmt::Formatter &printTemplateArgs(CoqPrinter &,
                                      llvm::ArrayRef<clang::TemplateArgument>);
    fmt::Formatter &
    printTemplateArgs(CoqPrinter &,
                      llvm::ArrayRef<clang::TemplateArgumentLoc>);

    // Print all template arguments in scope for a declaration as a Rocq
    // [list temp_arg].
    fmt::Formatter &printTemplateArgsForDecl(CoqPrinter &,
                                             const clang::Decl &);

    // Print template parameter references in the Rocq sort required by their
    // use site.
    fmt::Formatter &printTemplateTypeParamRef(
        CoqPrinter &, const clang::TemplateTypeParmDecl *, loc::loc);
    fmt::Formatter &printTemplateTypeParamRef(CoqPrinter &, unsigned depth,
                                              unsigned index, loc::loc);
    fmt::Formatter &printTemplateValueParamRef(CoqPrinter &, unsigned depth,
                                               unsigned index,
                                               const clang::Expr *, loc::loc);

    // Types

    // Expression type with its value category represented by reference types.
    fmt::Formatter &printDeclType(CoqPrinter &, const clang::Expr *);

    /// Print [qt] as the type of a value: without the [Trealigned] that a
    /// realigned typedef at its head would print (see [typedefAlign]), since
    /// alignment is a property of objects. Types under [qt], such as the
    /// pointee of a pointer, keep theirs.
    fmt::Formatter &printValueQualType(CoqPrinter &print,
                                       const clang::QualType &qt, loc::loc loc);

    /// Print [e], which initializes an object or binds a reference of type
    /// [dest] (a variable, a parameter, a returned object, an assigned
    /// object, an element, a member), converted to [dest] where the types
    /// differ only by the alignments cpp2v prints (see [typedefAlign]).
    /// Clang has no node for such a conversion, since the types are the
    /// same, but in BRiCk they are not: a pointer to an [int] is not a
    /// pointer to a [Trealigned 32 Tint]. The conversion is a [Cnoop], whose
    /// rule makes the prover show that the value has the new type, or that
    /// the referenced object has the new alignment.
    fmt::Formatter &printExprAt(CoqPrinter &print, const clang::Expr *e,
                                const clang::QualType &dest,
                                OpaqueNames &names);
    fmt::Formatter &printExprAt(CoqPrinter &print, const clang::Expr *e,
                                const clang::QualType &dest);

    /// As [printExprAt], where [e] initializes an object that the program has
    /// (see [placedPrvalues]): a variable, a returned object, an element or the
    /// object of a new-expression, but not a parameter. For a member, see
    /// [printMemberInitAt].
    fmt::Formatter &printInitAt(CoqPrinter &print, const clang::Expr *e,
                                const clang::QualType &dest,
                                OpaqueNames &names);
    fmt::Formatter &printInitAt(CoqPrinter &print, const clang::Expr *e,
                                const clang::QualType &dest);

    /// Print [e], which initializes the member [field]: as [printInitAt], or as
    /// [printExprAt] for a packed or [[no_unique_address]] member. GCC can
    /// initialize the latter, and a base class, with a copy of an object that it
    /// makes.
    fmt::Formatter &printMemberInitAt(CoqPrinter &print, const clang::Expr *e,
                                      const clang::FieldDecl &field,
                                      OverlappingInit kind,
                                      OpaqueNames &names);

    /// Print [e], which initializes a base class subobject or the object of a
    /// delegating constructor, of type [dest].
    fmt::Formatter &printBaseInitAt(CoqPrinter &print, const clang::Expr *e,
                                    const clang::QualType &dest,
                                    OverlappingInit kind, OpaqueNames &names);

    fmt::Formatter &printQualType(CoqPrinter &print, const clang::QualType &qt,
                                  loc::loc loc);
    fmt::Formatter &printQualTypeOption(CoqPrinter &print,
                                        const clang::QualType &qt,
                                        loc::loc loc);
    // Print the canonical type of [qt] with its innermost array element type
    // wrapped as [Trealigned align _], [align] in bytes. Qualifiers of the
    // element type go outside the wrapper.
    // Print the type of the variable [decl], wrapping its scalar element type
    // in [Trealigned] when Clang aligns the variable less than BRiCk assumes
    // for that type (e.g. a variable of a typedef with
    // <<__attribute__((aligned(1)))>>).
    fmt::Formatter &printVarType(CoqPrinter &print, const clang::VarDecl &decl);
    fmt::Formatter &printRealignedQualType(CoqPrinter &print,
                                           const clang::QualType &qt,
                                           uint64_t align, loc::loc loc);
    // TODO: Deprecate
    fmt::Formatter &printType(CoqPrinter &print, const clang::Type &type,
                              loc::loc loc);
    fmt::Formatter &printType(CoqPrinter &print, const clang::Type *t,
                              loc::loc loc);

    fmt::Formatter &printQualifier(CoqPrinter &, bool is_const,
                                   bool is_volatile) const;
    fmt::Formatter &printQualifier(CoqPrinter &,
                                   const clang::QualType &qt) const;

    fmt::Formatter &printValCat(CoqPrinter &, const clang::Expr *d);

    fmt::Formatter &printCallingConv(CoqPrinter &, clang::CallingConv,
                                     loc::loc);
    fmt::Formatter &printCallingConv(CoqPrinter &, const clang::FunctionDecl &);

    fmt::Formatter &printVariadic(CoqPrinter &, bool) const;

    fmt::Formatter &printExceptionSpec(CoqPrinter &,
                                       const clang::FunctionDecl &);

    /// Print the `list attr.t` of a declaration: every attribute except
    /// no-op ones and implicit ones on builtins and implicit declarations
    /// (see `skipAttr`),
    /// as `attr.Other "<attribute kind>" "<pretty-printed attribute>"`.
    /// With `onType`, the attributes are those of a typedef at a use of
    /// the typedef, and `aligned` is skipped (see `skipAttr`).
    fmt::Formatter &printAttrs(CoqPrinter &, const clang::Decl &,
                               bool onType = false);

    /// Whether an attribute kind has no effect on the abstract machine;
    /// cpp2v does not print those.
    static bool isNoOpAttr(clang::attr::Kind);

    /// Whether `printAttrs` would print a non-empty list for this
    /// declaration.
    bool hasPrintedAttrs(const clang::Decl &, bool onType = false);

    // Whether [printQualType] prints a scalar, class or array type with its
    // own constructor at the head, below qualifiers and [Trealigned]: not
    // [Tattributed] or [Tunsupported], and no qualifiers around an array.
    bool printsPlainHead(clang::QualType);

    /// Print one attribute as an `attr.t`, given its kind and, when it is
    /// available and explicit, the attribute itself.
    fmt::Formatter &printAttr(CoqPrinter &, clang::attr::Kind,
                              const clang::Attr *);

    unsigned getTypeSize(const clang::BuiltinType *type) const;

    // Expressions

    fmt::Formatter &printExpr(CoqPrinter &, const clang::Expr *d,
                              OpaqueNames &li);
    fmt::Formatter &printExpr(CoqPrinter &, const clang::Expr *d);

    fmt::Formatter &printValueDeclExpr(CoqPrinter &, const clang::ValueDecl *,
                                       OpaqueNames &);
    fmt::Formatter &printValueDeclExpr(CoqPrinter &, const clang::ValueDecl *);

    // Whether Clang or GCC can give the object of [decl], a structured binding
    // declaration at block scope, less alignment than its type has in BRiCk.
    // For an array, this is conservative: it refuses each initializer that uses
    // an array type with a lower alignment and the same type of elements. It
    // trusts the type that Clang gives a declaration, which GCC can give a lower
    // alignment, as in <<decltype(c ? a : b) r = b; auto [x, y] = r;>>.
    bool underAlignedBinding(const clang::DecompositionDecl &decl);

    // Prints [Eunsupported] in the place of the initializer of [decl]: the
    // hidden variable of a structured binding declaration with static or
    // thread storage duration, a variable that holds one of its bindings, or
    // the hidden variable of an under-aligned structured binding declaration
    // ([underAlignedBinding]).
    fmt::Formatter &printUnsupportedBindingInit(CoqPrinter &,
                                                const clang::VarDecl &decl);

    // TODO: Discuss. Rename to printFunctionParamName.
    fmt::Formatter &printParamName(CoqPrinter &, const clang::ParmVarDecl *d);

    // Statements

    fmt::Formatter &printStmt(CoqPrinter &, const clang::Stmt *s);

    // true if printed. [vla_bounds_printed]: the caller printed the array
    // bounds that the declaration of a variable evaluates (see [VlaBounds]).
    bool printLocalDecl(CoqPrinter &, const clang::Decl *d,
                        bool vla_bounds_printed = false);

    // Variably modified types (GNU variable-length arrays in C++)

    /// The array bounds that clang evaluates where a variably modified type
    /// is declared, as `CodeGenFunction::EmitVariablyModifiedType` does.
    struct VlaBounds {
        /// The bounds, in evaluation order.
        std::vector<const clang::Expr *> bounds;
        /// Why cpp2v cannot print the evaluation, if it cannot.
        std::optional<std::string> unsupported;

        bool empty() const { return bounds.empty() && !unsupported; }
    };

    /// Add the bounds that a declaration of type [type] evaluates.
    static void vlaBounds(clang::QualType type, VlaBounds &,
                          const clang::ASTContext &);

    /// The bounds that the declaration of the variable [decl] evaluates,
    /// before its initializer. None for a variable-length array itself.
    static VlaBounds varVlaBounds(const clang::VarDecl &decl);

    /// The bounds that a call of [decl] evaluates on entry, for its
    /// parameters.
    static VlaBounds paramVlaBounds(const clang::FunctionDecl &decl);

    /// Print the [Dvla_bounds] declaration of [bounds].
    fmt::Formatter &printVlaBounds(CoqPrinter &,
                                   const std::vector<const clang::Expr *> &);

    /// Print the body of the function definition [decl], preceded by the
    /// evaluation of the bounds of its parameter types.
    fmt::Formatter &printFunctionBody(CoqPrinter &,
                                      const clang::FunctionDecl &decl,
                                      const clang::Stmt *body);

    // Declarations

    // true if printed
    bool printDecl(CoqPrinter &, const clang::Decl *d);

    // Notation

    fmt::Formatter &printField(CoqPrinter &, const clang::ValueDecl *);
};
