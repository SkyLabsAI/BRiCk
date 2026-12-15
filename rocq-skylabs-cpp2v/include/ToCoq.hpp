/*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#pragma once
#include "Formatter.hpp"
#include "Trace.hpp"
#include <clang/AST/ASTConsumer.h>
#include <clang/AST/ASTContext.h>
#include <clang/AST/ASTMutationListener.h>
#include <llvm/ADT/DenseMap.h>
#include <llvm/ADT/SetVector.h>
#include <cstddef>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace clang {
class TranslationUnitDecl;
}

class CoqPrinter;
class Cache;
class Module;

namespace clang {
class CompilerInstance;
class Scope;
}

// The plan of [ToCoqConsumer] to deduce return types in one source file.
// A failed speculative instantiation can leave changes in the AST that cpp2v
// cannot undo. Thus cpp2v prints a translation unit only from a parse in
// which no speculative instantiation failed. If one failed, cpp2v parses the
// file again and deduces only the functions whose deduction succeeded.
struct DeductionPlan {
    // The number of candidate functions in the first parse.
    std::optional<std::size_t> candidates;
    // After the first parse: the candidates to deduce, by position.
    std::vector<bool> deduce;
    // The consumer sets it when a speculative instantiation failed. Then it
    // did not print the translation unit.
    bool parse_again = false;
};

class ToCoqConsumer : public clang::ASTConsumer, clang::ASTMutationListener {
public:
    using path = std::optional<std::string>;
    // Implicit special members that elaboration defines at the end of the
    // translation unit.
    using DeferredDefaults = llvm::SetVector<clang::FunctionDecl *>;
    explicit ToCoqConsumer(
        clang::CompilerInstance *compiler, const path output_file,
        const path templates_file, const path name_test_file, Trace::Mask trace,
        bool comment, bool sharing, bool type_check, bool output_templates,
        bool elaborate = true, bool typedefs = false,
        std::optional<std::string> &&interactive = std::optional<std::string>(),
        std::optional<std::string> &&attributes = std::optional<std::string>(),
        DeductionPlan *deduction_plan = nullptr)
        : compiler_(compiler), output_file_(output_file),
          templates_file_(templates_file), name_test_file_(name_test_file),
          trace_(trace), comment_{comment}, sharing_{sharing},
          elaborate_(elaborate), check_types_{type_check},
          output_templates_{output_templates}, typedefs_{typedefs},
          interactive_{std::move(interactive)},
          attributes_{std::move(attributes)}, deduction_plan_{deduction_plan} {}

public:
    // Implementation of `clang::ASTConsumer`
    virtual void HandleTranslationUnit(clang::ASTContext &Context) override;

    virtual void HandleTagDeclDefinition(clang::TagDecl *decl) override;
    virtual bool HandleTopLevelDecl(clang::DeclGroupRef decl) override;
    virtual void
    HandleInlineFunctionDefinition(clang::FunctionDecl *decl) override;
    virtual void
    HandleCXXImplicitFunctionInstantiation(clang::FunctionDecl *decl) override;
    virtual clang::ASTMutationListener *GetASTMutationListener() override {
        return this;
    }

public:
    // Implementation of clang::ASTMutationListener
    virtual void AddedCXXTemplateSpecialization(
        const clang::ClassTemplateDecl *TD,
        const clang::ClassTemplateSpecializationDecl *D) override {
        // TODO [const_cast] is a code-smell.
        // The implementation calls this method from a non-`const` method.
        // it is not clear why this method should take a
        // `const ClassTemplateSpecializationDecl` rather than a non-`const`
        // See question:
        // https://stackoverflow.com/questions/76085015/using-clangs-astconsumer-to-force-generation-of-implicit-members
        elab(const_cast<clang::ClassTemplateSpecializationDecl *>(D), true);
    }

    virtual void
    FunctionDefinitionInstantiated(const clang::FunctionDecl *D) override {
        if (speculation_)
            speculation_->instantiated.push_back(
                const_cast<clang::FunctionDecl *>(D));
    }

    // Clang calls this after it defines the implicit or defaulted member
    // [D].
    virtual void
    CompletedImplicitDefinition(const clang::FunctionDecl *D) override {
        if (speculation_)
            speculation_->implicit_definitions.push_back(
                const_cast<clang::FunctionDecl *>(D));
    }

    // Clang calls this before it changes the type of [D] and of its
    // redeclarations.
    virtual void ResolvedExceptionSpec(const clang::FunctionDecl *D) override {
        if (speculation_)
            for (auto *redecl : D->redecls())
                speculation_->old_types.emplace_back(
                    const_cast<clang::FunctionDecl *>(redecl),
                    redecl->getType());
    }

private:
    void toCoqModule(clang::ASTContext *ctxt, clang::TranslationUnitDecl *decl);
    void elab(clang::Decl *, bool rec = false);
    bool defineIfValid(clang::FunctionDecl *);
    void defineDeferredDefaults();
    bool deduceIfValid(clang::FunctionDecl *);
    bool deduceReturnTypes(clang::TranslationUnitDecl *);

    void writeTemplates(const char *name, Cache &cache, fmt::Formatter &fmt,
                        clang::ASTContext &ctxt, ::Module &mod,
                        bool noimport = false);
    void writeStatic(const char *name, Cache &cache, fmt::Formatter &fmt,
                     clang::ASTContext &ctxt, ::Module &mod,
                     bool noimport = false);

private:
    clang::CompilerInstance *compiler_;
    const path output_file_;
    const path templates_file_;
    const path name_test_file_;
    const Trace::Mask trace_;
    const bool comment_;
    const bool sharing_;
    const bool elaborate_;
    const bool check_types_;
    const bool output_templates_;
    const bool typedefs_;
    const std::optional<std::string> interactive_;
    const std::optional<std::string> attributes_;
    DeferredDefaults deferred_defaults_;
    DeductionPlan *const deduction_plan_;
    // The scope of the translation unit, for [defineDeferredDefaults].
    clang::Scope *tu_scope_ = nullptr;
    // The changes that clang makes to other functions while [defineIfValid]
    // or [deduceIfValid] runs.  If the definition or the deduction fails, the
    // function undoes them.
    struct Speculation {
        // The function definitions that clang instantiates.
        std::vector<clang::FunctionDecl *> instantiated;
        // The implicit definitions that clang makes, for example of the
        // copy constructor of a member.
        std::vector<clang::FunctionDecl *> implicit_definitions;
        // The types of the functions whose exception specification clang
        // resolves, before the resolution.
        std::vector<std::pair<clang::FunctionDecl *, clang::QualType>>
            old_types;
    };
    Speculation *speculation_ = nullptr;
    // The types, before deduction, of the functions that [deduceReturnTypes]
    // tries to deduce.
    llvm::DenseMap<clang::FunctionDecl *, clang::QualType> undeduced_types_;
};
