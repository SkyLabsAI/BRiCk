/*
 * Copyright (c) 2023-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "Assert.hpp"
#include "DeclVisitorWithArgs.h"
#include "Filter.hpp"
#include "Formatter.hpp"
#include "FromClang.hpp"
#include "Location.hpp"
#include "Logging.hpp"
#include "ModuleBuilder.hpp"
#include "SpecCollector.hpp"
#include "ToCoq.hpp"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Basic/Builtins.h"
#include "clang/Basic/Diagnostic.h"
#include "clang/Basic/Version.inc"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Sema/Sema.h"
#include "llvm/Support/SaveAndRestore.h"
#include <set>

using namespace clang;

static raw_ostream &warning(loc::loc loc, const ASTContext &context,
                            StringRef msg) {
    auto &os = logging::unsupported();
    os << loc::prefix(loc, context) << "warning: " << msg << "\n";
    logging::debug() << loc::dump(loc, context);
    return os;
}

// Clang 19 to 21 spell this getter [getDefalutedOrDeletedInfo].  Clang 22
// corrects the spelling.
static FunctionDecl::DefaultedOrDeletedFunctionInfo *
getDefaultedOrDeletedInfo(const FunctionDecl *decl) {
#if CLANG_VERSION_MAJOR >= 22
    return decl->getDefaultedOrDeletedInfo();
#else
    return decl->getDefalutedOrDeletedInfo();
#endif
}

using Flags = ::Module::Flags;

class Elaborate : public DeclVisitorArgs<Elaborate, void, Flags> {
private:
    using Visitor = DeclVisitorArgs<Elaborate, void, Flags>;

    clang::CompilerInstance *const ci_;
    ToCoqConsumer::DeferredDefaults &deferred_;
    std::set<int64_t> visited_;
    const bool templates_;
    const bool trace_;
    bool recursive_;

    const ASTContext &getContext() const { return ci_->getASTContext(); }

    // Do not define [decl] now.  Clang instantiates templates at the end of
    // the translation unit ([temp.point]/7), when more types are complete.
    // An instantiation that fails here is not done again.
    void defer(FunctionDecl *decl) { deferred_.insert(decl); }

    void warning(const Decl *decl, StringRef msg) {
        ::warning(loc::of(decl), getContext(), msg);
    }

    void trace(StringRef what, const Decl &decl) {
        auto loc = loc::of(decl);
        if (loc::can_trace(loc)) {
            auto &os = llvm::errs();
            auto &context = decl.getASTContext();
            os << "[Elaborate] " << what << " " << loc::trace(loc, context)
               << "\n";
        }
    }

public:
    Elaborate(clang::CompilerInstance *ci,
              ToCoqConsumer::DeferredDefaults &deferred, bool templates,
              Trace::Mask trace, bool rec = false)
        : ci_(ci), deferred_(deferred), templates_(templates),
          trace_(trace & Trace::Elaborate), recursive_(rec) {}

    void Visit(Decl *d, Flags flags) {
        if (visited_.find(d->getID()) == visited_.end()) {
            visited_.insert(d->getID());
            Visitor::Visit(d, flags);
        }
    }

    void VisitDecl(const Decl *decl, Flags) {
        warning(decl, "cannot elaborate declaration");
    }

#define IGNORE(D)                                                              \
    void Visit##D(const D *, Flags) {}

    IGNORE(AccessSpecDecl)
    IGNORE(EmptyDecl)
    IGNORE(EnumConstantDecl)
    IGNORE(EnumDecl)
    IGNORE(FieldDecl)
    IGNORE(FileScopeAsmDecl)
    IGNORE(IndirectFieldDecl)
    IGNORE(StaticAssertDecl)
    IGNORE(TemplateTypeParmDecl)
    IGNORE(UsingDecl)
    IGNORE(UsingDirectiveDecl)
    IGNORE(UsingShadowDecl)
    IGNORE(UnresolvedUsingTypenameDecl)

    // TODO: These may impact structured names
    IGNORE(NamespaceAliasDecl)

    // Clang expands aliases, rather than specialize them
    IGNORE(TypeAliasTemplateDecl)
    IGNORE(TypedefNameDecl)

    // TODO (Discuss): Consider descending to elaborate structures
    // inside function bodies.
    IGNORE(FunctionTemplateDecl)
    IGNORE(FunctionDecl)

    // TODO (Discuss): If we ignore variables, why do we descend into
    // variable templates?
    IGNORE(VarDecl)

    void VisitVarTemplateDecl(const VarTemplateDecl *decl, Flags flags) {
        for (auto i : decl->specializations()) {
            this->Visit(i, flags.set_specialization());
        }
    }

    void VisitTranslationUnitDecl(const TranslationUnitDecl *decl,
                                  Flags flags) {
        always_assert(flags.none());

        for (auto i : decl->decls()) {
            this->Visit(i, flags);
        }
    }

    void GenerateImplicitMembers(CXXRecordDecl *decl, bool deprecated) {
        if (trace_ && decl)
            trace("special methods", *decl);
        Sema &sema = ci_->getSema();
        if (deprecated) {
            sema.ForceDeclarationOfImplicitMembers(decl);
            return;
        }
        GenerateUndeprecatedImplicitMembers(decl, sema);
    }

    void VisitCXXRecordDecl(CXXRecordDecl *decl, Flags flags) {
        if (decl->isImplicit() || decl->isDependentContext()) {
            return;
        }

        if (decl->isCompleteDefinition()) {
            // Do *not* generate deprecated members
            GenerateImplicitMembers(decl, false);
        }

        if (recursive_) {
            // find any static functions or fields
            for (auto i : decl->decls()) {
                Visit(i, flags);
            }
        }
    }

    void VisitCXXMethodDecl(CXXMethodDecl *decl, Flags) {
        if (decl->isDeleted() || (!templates_ && decl->isDependentContext()))
            return;

        if (not decl->getBody() && decl->isDefaulted()) {
            if (decl->isMoveAssignmentOperator()) {
                if (trace_)
                    trace("move assignment", *decl);

                defer(decl);
            } else if (decl->isCopyAssignmentOperator()) {
                if (trace_)
                    trace("copy assignment", *decl);

                defer(decl);
            } else {
                warning(decl, "cannot generate body for defaulted method");
            }
        }
    }

    void VisitNamespaceDecl(const NamespaceDecl *decl, Flags flags) {
        always_assert(flags.none());

        for (auto d : decl->decls()) {
            this->Visit(d, flags);
        }
    }

    void VisitLinkageSpecDecl(const LinkageSpecDecl *decl, Flags flags) {
        // TODO: This assertion would be off should we wind up
        // descending into function bodies.
        always_assert(flags.none());

        for (auto i : decl->decls()) {
            this->Visit(i, flags);
        }
    }

    void VisitCXXConstructorDecl(CXXConstructorDecl *decl, Flags flags) {
        if (decl->isDeleted())
            return;

        if (not decl->getBody() && decl->isDefaulted()) {
            if (decl->isDefaultConstructor()) {
                if (trace_)
                    trace("constructor", *decl);
                defer(decl);
            } else if (decl->isCopyConstructor()) {
                if (trace_)
                    trace("copy constructor", *decl);
                defer(decl);
            } else if (decl->isMoveConstructor()) {
                if (trace_)
                    trace("move constructor", *decl);
                defer(decl);
            } else {
                warning(decl, "unknown defaulted constructor");
            }
        }
    }

    void VisitCXXDestructorDecl(CXXDestructorDecl *decl, Flags) {
        if (decl->isDeleted())
            return;

        if (not decl->hasBody() && decl->isDefaulted()) {
            if (trace_)
                trace("destructor", *decl);
            defer(decl);
        }
    }

    void VisitClassTemplateDecl(const ClassTemplateDecl *decl, Flags flags) {
        for (auto i : decl->specializations()) {
            this->Visit(i, flags.set_specialization());
        }
    }

    void VisitFriendDecl(const FriendDecl *decl, Flags flags) {
        if (decl->getFriendDecl()) {
            this->Visit(decl->getFriendDecl(), flags);
        }
    }
};

void ToCoqConsumer::elab(Decl *d, bool rec) {
    Flags f{false, false};
    if (auto dc = dyn_cast<DeclContext>(d)) {
        f.in_template = dc->isDependentContext();
    }
    if (not f.in_template) {
        Elaborate(compiler_, deferred_defaults_, templates_file_.has_value(),
                  trace_, rec)
            .Visit(d, f);
    }
}

bool ToCoqConsumer::HandleTopLevelDecl(DeclGroupRef decl) {
    if (not tu_scope_)
        tu_scope_ = compiler_->getSema().TUScope;
    if (elaborate_) {
        for (auto i : decl) {
            elab(i, true);
        }
    }
    return true;
}

void ToCoqConsumer::HandleCXXImplicitFunctionInstantiation(FunctionDecl *decl) {
    if (elaborate_)
        elab(decl);
}

void ToCoqConsumer::HandleInlineFunctionDefinition(FunctionDecl *decl) {
    if (elaborate_)
        elab(decl);
}

void ToCoqConsumer::HandleTagDeclDefinition(TagDecl *decl) {
    if (elaborate_) {
        elab(decl);
    }
}

namespace {
// Collects the functions whose return type has a placeholder that clang did
// not deduce, and whose definition clang can instantiate. These are members
// of class template instances, and function template instances, that the
// program does not odr-use ([temp.inst]/11).
class UndeducedFunctions : public RecursiveASTVisitor<UndeducedFunctions> {
public:
    std::vector<FunctionDecl *> found;

    bool shouldVisitTemplateInstantiations() const { return true; }

    // Clang deduces the return types of the functions in a body when it
    // instantiates the body.
    bool TraverseStmt(Stmt *, DataRecursionQueue * = nullptr) { return true; }

    bool VisitFunctionDecl(FunctionDecl *fn) {
        if (not fn->isDependentContext() and not fn->isInvalidDecl() and
            fn->getReturnType()->isUndeducedType() and
            fn->getTemplateInstantiationPattern() != nullptr)
            found.push_back(fn);
        return true;
    }
};
} // namespace

// Make [fn] look as if clang did not instantiate its definition.  If a later
// definition needs [fn], clang then instantiates it again.
static void forgetInstantiation(FunctionDecl *fn) {
    fn->setBody(nullptr);
    // The instantiation added the local declarations of the body to [fn].  A
    // new instantiation adds new ones, so remove the old ones: they are not
    // in the new body.  Keep the parameters, which belong to the declaration.
    // Also keep the local classes and enumerations (for example the closure
    // type of a lambda): a specialization that clang made for the body can
    // use them as template arguments, and it stays.
    llvm::SmallVector<Decl *, 8> locals;
    for (auto *d : fn->decls())
        if (!isa<ParmVarDecl>(d) && !isa<TagDecl>(d) &&
            d->getDeclContext() == fn)
            locals.push_back(d);
    for (auto *d : locals)
        fn->removeDecl(d);
    if (auto *info = fn->getTemplateSpecializationInfo())
        info->setPointOfInstantiation(SourceLocation());
    else if (auto *info = fn->getMemberSpecializationInfo())
        info->setPointOfInstantiation(SourceLocation());
}

// Define [decl], an implicit special member function that the elaborator
// deferred.  The program does not odr-use [decl], so the definition is
// speculative.  Thus, if its body is ill-formed, restore the declaration and
// leave it without a body.  Also forget the function definitions that clang
// instantiated or implicitly defined for it, and the exception specifications
// that clang resolved for it: the program does not need them, and they can be
// ill-formed.  Clang does not report an error again when it uses them later,
// so a later definition could succeed although it is ill-formed.
bool ToCoqConsumer::defineIfValid(FunctionDecl *decl) {
    Sema &sema = compiler_->getSema();
    auto &diagnostics = compiler_->getDiagnostics();
    DiagnosticErrorTrap errors(diagnostics);
    const bool suppress_diagnostics = diagnostics.getSuppressAllDiagnostics();
    auto *const defaulted_info = getDefaultedOrDeletedInfo(decl);
    const QualType type = decl->getType();
    const bool invalid = decl->isInvalidDecl();
    const bool referenced = decl->isThisDeclarationReferenced();
    const bool will_have_body = decl->willHaveBody();
    const SourceLocation loc = decl->getLocation();

    Speculation speculation;
    speculation_ = &speculation;
    diagnostics.setSuppressAllDiagnostics(true);
    {
#if CLANG_VERSION_MAJOR >= 21
        Sema::GlobalEagerInstantiationScope eager_instantiations(sema, true,
                                                                 true);
#else
        Sema::GlobalEagerInstantiationScope eager_instantiations(sema, true);
#endif
        if (auto *ctor = dyn_cast<CXXConstructorDecl>(decl)) {
            if (ctor->isDefaultConstructor())
                sema.DefineImplicitDefaultConstructor(loc, ctor);
            else if (ctor->isCopyConstructor())
                sema.DefineImplicitCopyConstructor(loc, ctor);
            else if (ctor->isMoveConstructor())
                sema.DefineImplicitMoveConstructor(loc, ctor);
        } else if (auto *dtor = dyn_cast<CXXDestructorDecl>(decl)) {
            sema.DefineImplicitDestructor(loc, dtor);
        } else if (auto *method = dyn_cast<CXXMethodDecl>(decl)) {
            if (method->isMoveAssignmentOperator())
                sema.DefineImplicitMoveAssignment(loc, method);
            else if (method->isCopyAssignmentOperator())
                sema.DefineImplicitCopyAssignment(loc, method);
        }
        eager_instantiations.perform();
    }
    diagnostics.setSuppressAllDiagnostics(suppress_diagnostics);
    speculation_ = nullptr;

    if (!errors.hasErrorOccurred() && !decl->isInvalidDecl() &&
        decl->doesThisDeclarationHaveABody()) {
        return true;
    }

    decl->setBody(nullptr);
    if (defaulted_info)
        decl->setDefaultedOrDeletedInfo(defaulted_info);
    decl->setType(type);
    decl->setInvalidDecl(invalid);
    decl->setReferenced(referenced);
    decl->setWillHaveBody(will_have_body);
    for (auto *fn : speculation.instantiated)
        forgetInstantiation(fn);
    // The implicit definitions of other members can call functions whose
    // instantiation failed.  The loop in [defineDeferredDefaults] defines
    // these members again, each one on its own.
    for (auto *fn : speculation.implicit_definitions)
        if (fn != decl)
            fn->setBody(nullptr);
    // In reverse order, so that each function gets its first saved type.
    for (auto it = speculation.old_types.rbegin();
         it != speculation.old_types.rend(); ++it)
        it->first->setType(it->second);
    return false;
}

// Define the deferred members.  At this point, clang has already done the
// instantiations that the program needs, with all diagnostics.
void ToCoqConsumer::defineDeferredDefaults() {
    // At the end of the translation unit, clang sets [TUScope] to null, but
    // definitions use it, for example to look up builtins.  The parser keeps
    // the scope until [HandleTranslationUnit] returns.
    llvm::SaveAndRestore<Scope *> tu_scope(compiler_->getSema().TUScope,
                                           tu_scope_);
    // A definition can elaborate more declarations, which can defer more
    // members.  Thus use an index, because insertions move the elements.
    for (size_t i = 0; i < deferred_defaults_.size(); ++i) {
        FunctionDecl *decl = deferred_defaults_[i];
        // If the program odr-uses [decl], clang has already defined it.
        if (decl->doesThisDeclarationHaveABody() || decl->willHaveBody() ||
            decl->isDeleted() || decl->isInvalidDecl())
            continue;
        // A failed definition is not an error: the program does not use
        // [decl].  cpp2v prints [decl] without a body.
        if (!defineIfValid(decl) && (trace_ & Trace::Elaborate)) {
            auto loc = loc::of(decl);
            if (loc::can_trace(loc))
                llvm::errs() << "[Elaborate] discarded ill-formed definition of "
                             << loc::trace(loc, decl->getASTContext()) << "\n";
        }
    }
    deferred_defaults_.clear();
}

// Instantiate the definition of [fn] to deduce its return type. The program
// does not odr-use [fn], so the instantiation is speculative: it can be
// ill-formed although the program is valid. Thus, suppress the diagnostics,
// and if an error occurs, undo the changes of the instantiation to the AST,
// so that the return type of [fn] stays undeduced. A later instantiation
// that needs a function that this one instantiated, instantiates it again.
bool ToCoqConsumer::deduceIfValid(FunctionDecl *fn) {
    Sema &sema = compiler_->getSema();
    auto &diagnostics = compiler_->getDiagnostics();
    DiagnosticErrorTrap errors(diagnostics);
    const bool suppress_diagnostics = diagnostics.getSuppressAllDiagnostics();
    const bool invalid = fn->isInvalidDecl();
    const bool will_have_body = fn->willHaveBody();

    Speculation speculation;
    speculation_ = &speculation;
    diagnostics.setSuppressAllDiagnostics(true);
    {
        // Also instantiate the definitions that the body of [fn] needs, so
        // that their errors are errors of this speculation.
#if CLANG_VERSION_MAJOR >= 21
        Sema::GlobalEagerInstantiationScope eager_instantiations(sema, true,
                                                                 true);
#else
        Sema::GlobalEagerInstantiationScope eager_instantiations(sema, true);
#endif
        sema.DeduceReturnType(fn, fn->getLocation(), /*Diagnose=*/false);
        eager_instantiations.perform();
    }
    diagnostics.setSuppressAllDiagnostics(suppress_diagnostics);
    speculation_ = nullptr;

    if (!errors.hasErrorOccurred() && !fn->isInvalidDecl() &&
        !fn->getReturnType()->isUndeducedType()) {
        return true;
    }

    forgetInstantiation(fn);
    fn->setInvalidDecl(invalid);
    fn->setWillHaveBody(will_have_body);
    for (auto *instance : speculation.instantiated)
        forgetInstantiation(instance);
    for (auto *implicit : speculation.implicit_definitions)
        implicit->setBody(nullptr);
    // In reverse order, so that each function gets its first saved type.
    for (auto it = speculation.old_types.rbegin();
         it != speculation.old_types.rend(); ++it)
        it->first->setType(it->second);
    // Deduction changes the types of all the redeclarations. Restore the
    // types of the functions that [deduceReturnTypes] found undeduced, among
    // them [fn].
    for (auto &[decl, type] : undeduced_types_)
        if (not decl->getReturnType()->isUndeducedType() and
            not decl->isDefined())
            decl->setType(type);
    return false;
}

// Deduce the return types that clang did not deduce, so that cpp2v can print
// the declarations of these functions with their types. A translation unit
// that does not call such a function (for example the translation unit of a
// header) then has the same declaration as a unit that calls it. At this
// point, clang has already done the instantiations that the program needs,
// with all diagnostics.
//
// Return false if a deduction failed and [deduction_plan_] asks for a new
// parse. The undo of [deduceIfValid] is not complete: for example, local
// classes, closure types and variable instantiations stay. Thus, do not print
// a unit after a failed deduction. In the new parse, no deduction fails if
// the deductions that succeeded do not depend on the ones that failed. The
// unit is then the unit of the program that also calls the deduced
// functions.
bool ToCoqConsumer::deduceReturnTypes(TranslationUnitDecl *tu) {
    llvm::SaveAndRestore<Scope *> tu_scope(compiler_->getSema().TUScope,
                                           tu_scope_);
    UndeducedFunctions undeduced;
    undeduced.TraverseDecl(tu);
    const auto count = undeduced.found.size();
    std::vector<bool> deduce(count, true);
    if (auto *plan = deduction_plan_) {
        if (not plan->candidates)
            plan->candidates = count;
        else if (*plan->candidates == count and plan->deduce.size() == count)
            deduce = plan->deduce;
        else
            // This parse is not the same as the first one.
            deduce.assign(count, false);
    }

    for (auto *fn : undeduced.found)
        for (auto *redecl : fn->redecls())
            undeduced_types_.try_emplace(redecl, redecl->getType());
    std::vector<bool> succeeded(count, false);
    bool failed = false;
    for (std::size_t i = 0; i < count; ++i) {
        auto *fn = undeduced.found[i];
        // An earlier instantiation can deduce [fn].
        if (deduce[i] and fn->getReturnType()->isUndeducedType() and
            not fn->isInvalidDecl()) {
            if (deduceIfValid(fn))
                succeeded[i] = true;
            else
                failed = true;
        }
    }
    undeduced_types_.clear();

    if (auto *plan = deduction_plan_) {
        plan->parse_again = failed;
        if (failed)
            plan->deduce = std::move(succeeded);
        return not failed;
    }
    return true;
}
