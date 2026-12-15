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
    std::set<int64_t> visited_;
    const bool templates_;
    const bool trace_;
    bool recursive_;

    const ASTContext &getContext() const { return ci_->getASTContext(); }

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
    Elaborate(clang::CompilerInstance *ci, bool templates, Trace::Mask trace,
              bool rec = false)
        : ci_(ci), templates_(templates),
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
            } else if (decl->isCopyAssignmentOperator()) {
                if (trace_)
                    trace("copy assignment", *decl);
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
            } else if (decl->isCopyConstructor()) {
                if (trace_)
                    trace("copy constructor", *decl);
            } else if (decl->isMoveConstructor()) {
                if (trace_)
                    trace("move constructor", *decl);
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
        Elaborate(compiler_, templates_file_.has_value(), trace_, rec)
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
    if (elaborate_)
        elab(decl);
}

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

// Add to [deferred_defaults_] the defaulted special members of the classes
// that [fd] declares: closure types of lambda expressions
// ([expr.prim.lambda.closure]) and local classes, in its body and in its
// default arguments. Clang adds these classes to the function, not to a
// namespace.
void ToCoqConsumer::collectLocalDefaults(FunctionDecl *fd) {
    if (fd->isDependentContext() || fd->isInvalidDecl())
        return;
    for (auto *d : fd->decls())
        if (auto *rd = dyn_cast<CXXRecordDecl>(d))
            collectDefaults(rd);
}

// The same, for each specialization of [ftd]. A definition can add
// specializations, so copy the list first.
void ToCoqConsumer::collectLocalDefaults(FunctionTemplateDecl *ftd) {
    SmallVector<FunctionDecl *, 8> specs(ftd->specializations().begin(),
                                         ftd->specializations().end());
    for (auto *spec : specs)
        collectLocalDefaults(spec);
}

// The same, for a function that a friend declaration defines.
void ToCoqConsumer::collectLocalDefaults(FriendDecl *fr) {
    if (auto *nd = fr->getFriendDecl()) {
        if (auto *ftd = dyn_cast<FunctionTemplateDecl>(nd))
            collectLocalDefaults(ftd);
        else if (auto *fd = dyn_cast<FunctionDecl>(nd))
            collectLocalDefaults(fd);
    }
}

// Add to [deferred_defaults_] the defaulted special members of the class
// [rd], of its member classes and of the local classes of its member
// functions, that have no body.
void ToCoqConsumer::collectDefaults(CXXRecordDecl *rd) {
    if (!rd->isCompleteDefinition() || rd->isDependentContext() ||
        rd->isInvalidDecl())
        return;
    // Without elaboration, cpp2v prints the implicit members that clang did
    // not declare as placeholders, and a trivial placeholder has a
    // [Defaulted] body.  Clang decides whether a default constructor is
    // deleted only when it declares the constructor, so a placeholder cannot
    // tell it.  Thus declare the implicit default constructors here; the loop
    // below then defines the non-trivial ones when the definition is valid.
    // Data classes need the default constructor of a class that the
    // translation unit does not construct.
    if (!elaborate_ && rd->needsImplicitDefaultConstructor())
        compiler_->getSema().DeclareImplicitDefaultConstructor(rd);
    // The elaborator does not visit closure types and local classes, so
    // declare their implicit special members here: a by-value copy of a
    // closure ([class.temporary]/3) calls its move constructor.
    if (rd->isLambda() || rd->isLocalClass())
        GenerateUndeprecatedImplicitMembers(rd, compiler_->getSema());
    for (auto *d : rd->decls()) {
        if (auto *nested = dyn_cast<CXXRecordDecl>(d)) {
            collectDefaults(nested);
        } else if (auto *ctd = dyn_cast<ClassTemplateDecl>(d)) {
            collectDefaults(ctd);
        } else if (auto *ftd = dyn_cast<FunctionTemplateDecl>(d)) {
            collectLocalDefaults(ftd);
        } else if (auto *fr = dyn_cast<FriendDecl>(d)) {
            collectLocalDefaults(fr);
        } else if (auto *md = dyn_cast<CXXMethodDecl>(d)) {
            collectLocalDefaults(md);
            if (!md->isDefaulted() || md->isDeleted() ||
                md->doesThisDeclarationHaveABody() || md->willHaveBody() ||
                md->isInvalidDecl())
                continue;
            // Without elaboration, do not define a trivial member: it prints
            // as [Defaulted] without a definition (see [printUndefinedDefault]
            // in <<PrintDecl.cpp>>).
            if (!elaborate_ && md->isTrivial())
                continue;
            auto *ctor = dyn_cast<CXXConstructorDecl>(md);
            if ((ctor && (ctor->isDefaultConstructor() ||
                          ctor->isCopyOrMoveConstructor())) ||
                isa<CXXDestructorDecl>(md) || md->isCopyAssignmentOperator() ||
                md->isMoveAssignmentOperator())
                deferred_defaults_.insert(md);
        }
    }
}

void ToCoqConsumer::collectDefaults(ClassTemplateDecl *ctd) {
    // A definition can add specializations, so copy the list first.
    SmallVector<ClassTemplateSpecializationDecl *, 8> specs(
        ctd->specializations().begin(), ctd->specializations().end());
    for (auto *spec : specs)
        collectDefaults(spec);
}

void ToCoqConsumer::collectDefaults(DeclContext *dc) {
    for (auto *d : dc->decls()) {
        if (auto *rd = dyn_cast<CXXRecordDecl>(d))
            collectDefaults(rd);
        else if (auto *ctd = dyn_cast<ClassTemplateDecl>(d))
            collectDefaults(ctd);
        else if (isa<NamespaceDecl, LinkageSpecDecl, ExportDecl>(d))
            collectDefaults(cast<DeclContext>(d));
        else if (auto *ftd = dyn_cast<FunctionTemplateDecl>(d))
            collectLocalDefaults(ftd);
        else if (auto *fd = dyn_cast<FunctionDecl>(d))
            collectLocalDefaults(fd);
    }
}

// Define the defaulted special members that have no body, in every mode.
// Without elaboration, cpp2v does not declare the implicit special members,
// so it defines only the members that clang declared.
// At this point, clang has already done the instantiations that the program
// needs, with all diagnostics.
void ToCoqConsumer::defineDeferredDefaults() {
    // At the end of the translation unit, clang sets [TUScope] to null, but
    // definitions use it, for example to look up builtins.  The parser keeps
    // the scope until [HandleTranslationUnit] returns.
    llvm::SaveAndRestore<Scope *> tu_scope(compiler_->getSema().TUScope,
                                           tu_scope_);
    // A definition can instantiate more classes, with more members.  Thus
    // collect the members again after the definitions, until there are no
    // new members.  [deferred_defaults_] keeps the members that cpp2v tried
    // to define, so cpp2v tries each member once.
    size_t i = 0;
    while (true) {
        collectDefaults(
            compiler_->getASTContext().getTranslationUnitDecl());
        if (i == deferred_defaults_.size())
            break;
        for (; i < deferred_defaults_.size(); ++i) {
            FunctionDecl *decl = deferred_defaults_[i];
            // If the program odr-uses [decl], clang has already defined it.
            if (decl->doesThisDeclarationHaveABody() ||
                decl->willHaveBody() || decl->isDeleted() ||
                decl->isInvalidDecl())
                continue;
            // A failed definition is not an error: the program does not
            // use [decl].  cpp2v prints [decl] without a body.
            if (!defineIfValid(decl) && (trace_ & Trace::Elaborate)) {
                auto loc = loc::of(decl);
                if (loc::can_trace(loc))
                    llvm::errs()
                        << "[Elaborate] discarded ill-formed definition of "
                        << loc::trace(loc, decl->getASTContext()) << "\n";
            }
        }
    }
    deferred_defaults_.clear();
}
