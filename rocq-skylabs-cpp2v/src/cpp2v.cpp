/*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 *
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 *
 * This file is based on the tutorial here:
 * https://clang.llvm.org/docs/LibASTMatchersTutorial.html
 * See the LICENSE-LLVM file in the repositroy root for details.
 *
 */
#include "clang/AST/ASTConsumer.h"
#include "clang/Basic/Diagnostic.h"
#include "clang/Basic/Version.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendAction.h"
#include "clang/Frontend/TextDiagnosticPrinter.h"
#include "clang/Tooling/CommonOptionsParser.h"
#include "clang/Tooling/Tooling.h"
#include <optional>
#include <sys/utsname.h>
// Declares clang::SyntaxOnlyAction.
#include "clang/Frontend/FrontendActions.h"
// Declares llvm::cl::extrahelp.
#include "Logging.hpp"
#include "ToCoq.hpp"
#include "Trace.hpp"
#include "Version.hpp"
#include "llvm/Support/CommandLine.h"
#include <cstdlib>
#include <sstream>
#include <string>
#include <vector>

using namespace clang;
using namespace clang::tooling;
using namespace llvm;

// Apply a custom category to all command-line options so that they are the
// only ones displayed.
static cl::OptionCategory Cpp2V("cpp2v options");

// CommonOptionsParser declares HelpMessage with a description of the common
// command-line options related to the compilation database and input files.
// It's nice to have this help message in all tools.
static cl::extrahelp CommonHelp(
    "\nACTUAL USAGE: cpp2v [cpp2v options] <source> -- [clang options]\n");

static cl::opt<std::string> VFileOutput("module",
                                        cl::desc("print translation unit"),
                                        cl::value_desc("filename"),
                                        cl::Optional, cl::cat(Cpp2V));

static cl::alias DashO("o", cl::desc("alias for --module"),
                       cl::value_desc("filename"), cl::aliasopt(VFileOutput));

static cl::opt<bool> Verbose("v", cl::desc("verbose"), cl::Optional,
                             cl::cat(Cpp2V));
static cl::opt<bool> Verboser("vv", cl::desc("verboser"), cl::Optional,
                              cl::cat(Cpp2V));
static cl::opt<bool> Quiet("q", cl::desc("quiet"), cl::Optional,
                           cl::cat(Cpp2V));

static cl::opt<bool> Comment("comment", cl::desc("include name comments"),
                             cl::Optional, cl::cat(Cpp2V));

static cl::opt<bool> NoElaborate(
    "no-elaborate",
    cl::desc("Do not declare the implicit special member functions. cpp2v "
             "still defines the defaulted ones that are declared, when the "
             "definition is valid."),
    cl::Optional, cl::cat(Cpp2V));

static cl::opt<bool> Elaborate(
    "elaborate",
    cl::desc("No effect (the default). cpp2v declares the implicit special "
             "member functions, and defines the defaulted ones when the "
             "definition is valid."),
    cl::Optional, cl::cat(Cpp2V));

static cl::opt<bool> Version("cpp2v-version",
                             cl::desc("print version and exit"), cl::Optional,
                             cl::ValueOptional, cl::cat(Cpp2V));

static cl::opt<std::string> Templates("templates", cl::desc("print templates"),
                                      cl::value_desc("filename"), cl::Optional,
                                      cl::cat(Cpp2V));

static cl::opt<bool>
    NoTemplates("no-templates",
                cl::desc("Do not include templates in the -o output"),
                cl::Optional, cl::cat(Cpp2V));

static cl::opt<bool> NoPruning(
    "no-pruning",
    cl::desc("Do not prune declarations that are unreachable from the main "
             "source file"),
    cl::Optional, cl::cat(Cpp2V));

static cl::opt<bool>
    NoSystem("no-system",
             cl::desc("Do not use the system clang resource directory"),
             cl::Optional, cl::cat(Cpp2V));

static cl::opt<std::string> NameTest("name-test",
                                     cl::desc("print structured names"),
                                     cl::value_desc("filename"), cl::Optional,
                                     cl::cat(Cpp2V));

static cl::opt<bool> CheckTypes("check-types",
                                cl::desc("check types of translation units"),
                                cl::Optional, cl::ValueOptional,
                                cl::cat(Cpp2V));

static cl::bits<Trace::Bit> TraceBits(
    "trace", cl::desc("print debug trace on fd 2 (can be repeated)"),
    cl::ZeroOrMore, cl::CommaSeparated,
    cl::values(clEnumValN(Trace::Bit::Elaborate, "Elaborate",
                          "trace definition of implicits"),
               clEnumValN(Trace::Bit::ModuleBuilder, "ModuleBuilder",
                          "trace declaration filter"),
               clEnumValN(Trace::Bit::Decl, "Decl",
                          "trace declaration printer"),
               clEnumValN(Trace::Bit::Name, "Name", "trace name printer"),
               clEnumValN(Trace::Bit::Type, "Type", "trace type printer"),
               clEnumValN(Trace::Bit::Local, "Local",
                          "trace local declaration printer"),
               clEnumValN(Trace::Bit::Stmt, "Stmt", "trace statement printer"),
               clEnumValN(Trace::Bit::Expr, "Expr", "trace expression printer"),
               clEnumValN(Trace::Bit::ALL, "ALL", "trace everything")),
    cl::cat(Cpp2V));

static cl::opt<bool> NoSharing("no-sharing", cl::desc("disable sharing"),
                               cl::Optional, cl::ValueOptional, cl::cat(Cpp2V));

static cl::opt<bool>
    NoAliases("no-aliases",
              cl::desc("do not emit typedef and using declarations"),
              cl::Optional, cl::ValueOptional, cl::cat(Cpp2V));

static cl::opt<std::string>
    Interactive("for-interactive",
                cl::desc("INTERNAL USE: the output will be interpreted "
                         "directly within a process"),
                cl::value_desc("module_name"), cl::Optional, cl::cat(Cpp2V));

static cl::opt<std::string>
    Attributes("attributes", cl::desc("Attributes to pass to the [cpp.prog]"),
               cl::value_desc("attrs"), cl::Optional, cl::cat(Cpp2V));

class ToCoqAction : public clang::ASTFrontendAction {
public:
    virtual std::unique_ptr<clang::ASTConsumer>
    CreateASTConsumer(clang::CompilerInstance &Compiler,
                      llvm::StringRef InFile) override {
#if 0
	Compiler.getInvocation().getLangOpts()->CommentOpts.BlockCommandNames.push_back(
		"with");
	Compiler.getInvocation().getLangOpts()->CommentOpts.BlockCommandNames.push_back(
		"internal");
	for (auto i :
		 Compiler.getInvocation().getLangOpts()->CommentOpts.BlockCommandNames) {
		llvm::errs() << i << "\n";
	}
#endif

        if (Compiler.getDiagnostics().getNumErrors() > 0) {
            return nullptr;
        }
        bool should_elaborate = true;
        if (Elaborate) {
            should_elaborate = true;
        }
        if (NoElaborate) {
            should_elaborate = false;
        }
        auto *result = new ToCoqConsumer(
            &Compiler, to_opt(VFileOutput), to_opt(Templates), to_opt(NameTest),
            Trace::fromBits(TraceBits.getBits()), Comment, !NoSharing,
            CheckTypes, !NoTemplates, !NoPruning, should_elaborate, !NoAliases,
            to_opt(Interactive), to_opt(Attributes));
        return std::unique_ptr<clang::ASTConsumer>(result);
    }

    template <typename T> std::optional<T> to_opt(const cl::opt<T> &val) {
        if (val.empty()) {
            return std::optional<T>();
        } else {
            return std::optional<T>(val.getValue());
        }
    }

    virtual bool BeginSourceFileAction(CompilerInstance &CI) override {
        return this->clang::ASTFrontendAction::BeginSourceFileAction(CI);
    }
};

std::optional<std::string> getCommandOutput(const char *command) {
    std::string Result;
    std::array<char, 128> Buffer;
    std::unique_ptr<FILE, decltype(&pclose)> Pipe(popen(command, "r"), pclose);
    if (!Pipe) {
        return {}; // Fallback
    }
    while (fgets(Buffer.data(), Buffer.size(), Pipe.get()) != nullptr) {
        Result += Buffer.data();
    }
    // Trim trailing newline
    if (!Result.empty() && Result.back() == '\n') {
        Result.pop_back();
    }
    return {Result};
}

std::optional<std::string> getClangResourceDir() {
    return getCommandOutput("clang -print-resource-dir");
}

std::optional<std::string> getMacSysRoot() {
    return getCommandOutput("xcrun --show-sdk-path");
}

bool isDarwin() {
    struct utsname name;
    uname(&name);
    return strcmp(name.sysname, "Darwin") == 0;
}

std::optional<std::string> getEnv(const char *name) {
    if (const char *value = std::getenv(name)) {
        if (*value != '\0') {
            return std::string(value);
        }
    }
    return {};
}

std::vector<std::string> splitColonSeparated(const std::string &value) {
    std::vector<std::string> entries;
    std::stringstream stream(value);
    std::string entry;
    while (std::getline(stream, entry, ':')) {
        if (!entry.empty()) {
            entries.push_back(entry);
        }
    }
    return entries;
}

void addArg(ClangTool &Tool, const std::string &arg, const char *desc) {
    Tool.appendArgumentsAdjuster(
        getInsertArgumentAdjuster(std::vector<std::string>{arg},
                                  ArgumentInsertPosition::BEGIN));
    logging::log(logging::Level::VERBOSER) << "Using " << desc << ": " << arg
                                           << "\n";
}

void addArgs(ClangTool &Tool, const std::vector<std::string> &args,
             const char *desc) {
    Tool.appendArgumentsAdjuster(
        getInsertArgumentAdjuster(args, ArgumentInsertPosition::BEGIN));
    logging::log(logging::Level::VERBOSER) << "Using " << desc << "\n";
}

void addOpt(ClangTool &Tool, const char *opt, std::optional<std::string> value,
            const char *desc) {
    if (value.has_value()) {
        std::string arg{opt};
        arg += value.value();
        // Place this at the beginning of the arguments in case it is overloaded
        // later
        Tool.appendArgumentsAdjuster(getInsertArgumentAdjuster(
            arg.c_str(), ArgumentInsertPosition::BEGIN));
        logging::log(logging::Level::VERBOSER) << "Using " << arg << "\n";
    } else {
        logging::log(logging::Level::VERBOSER)
            << "Could not detect " << desc << ".\n";
    }
}

bool hasEnvToolchain() {
    return getEnv("CPP2V_TARGET").has_value() ||
           getEnv("CPP2V_SYSROOT").has_value() ||
           getEnv("CPP2V_GCC_TOOLCHAIN").has_value() ||
           getEnv("CPP2V_CXX_INCLUDE_DIRS").has_value();
}

void addEnvToolchainArgs(ClangTool &Tool) {
    addOpt(Tool, "-resource-dir=", getEnv("CPP2V_RESOURCE_DIR"),
           "CPP2V_RESOURCE_DIR");
    addOpt(Tool, "--target=", getEnv("CPP2V_TARGET"), "CPP2V_TARGET");
    addOpt(Tool, "--sysroot=", getEnv("CPP2V_SYSROOT"), "CPP2V_SYSROOT");
    addOpt(Tool, "--gcc-toolchain=", getEnv("CPP2V_GCC_TOOLCHAIN"),
           "CPP2V_GCC_TOOLCHAIN");

    if (auto dirs = getEnv("CPP2V_CXX_INCLUDE_DIRS")) {
        addArg(Tool, "-nostdinc++", "CPP2V_CXX_INCLUDE_DIRS");
        for (const auto &dir : splitColonSeparated(*dirs)) {
            addArgs(Tool, {"-isystem", dir}, "CPP2V_CXX_INCLUDE_DIRS entry");
        }
    }
}

int main(int argc, const char **argv) {
    auto MaybeOptionsParser = CommonOptionsParser::create(argc, argv, Cpp2V);
    if (not MaybeOptionsParser) {
        llvm::errs() << MaybeOptionsParser.takeError();
        return 1;
    }

    auto &OptionsParser = MaybeOptionsParser.get();

    if (Version) {
        llvm::errs() << "cpp2v version " << cpp2v::VERSION << "\n";
        return 0;
    }

    logging::set_level(logging::NONE);
    if (Verboser) {
        logging::set_level(logging::VERBOSER);
    } else if (Verbose) {
        logging::set_level(logging::VERBOSE);
    } else if (Quiet) {
        logging::set_level(logging::NONE);
    }

    auto DiagOptions = new DiagnosticOptions();
    ClangTool Tool(OptionsParser.getCompilations(),
                   OptionsParser.getSourcePathList());

    addEnvToolchainArgs(Tool);

    if (!NoSystem.getValue() && !hasEnvToolchain()) {
        addOpt(Tool, "-resource-dir=", getClangResourceDir(),
               "the system resource directory");

        logging::log(logging::Level::VERBOSER)
            << "Is this a Darwin platform (Mac/iOS)? " << isDarwin() << "\n";

        if (isDarwin()) {
            // XXX: On Mac, this lets us find the C++ stdlib that comes
            // with the _system_ SDK (say, clang 16), not the C++
            // stdlib that comes with the _user_ compiler.
            addOpt(Tool, "-isysroot", getMacSysRoot(),
                   "the Mac sysroot directory");
        }
    }

#if CLANG_VERSION_MAJOR > 20
    Tool.setDiagnosticConsumer(
        new clang::TextDiagnosticPrinter(llvm::errs(), *DiagOptions, false));
#else
    Tool.setDiagnosticConsumer(
        new clang::TextDiagnosticPrinter(llvm::errs(), DiagOptions, false));
#endif

    return Tool.run(newFrontendActionFactory<ToCoqAction>().get());
}
