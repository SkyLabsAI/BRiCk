/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "LocationTable.hpp"
#include "CoqPrinter.hpp"
#include "Formatter.hpp"
#include "Logging.hpp"
#include <clang/Basic/FileEntry.h>
#include <clang/Basic/SourceManager.h>
#include <limits>
#include <llvm/ADT/SmallString.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/Path.h>

using namespace clang;

namespace {

constexpr LocationTable::Index MAX_UINT63 =
    (std::numeric_limits<LocationTable::Index>::max() >> 1);

std::size_t hashCombine(std::size_t seed, LocationTable::Index value) {
    return seed ^ (std::hash<LocationTable::Index>{}(value) +
                   0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
}

[[noreturn]] void tableTooLarge(llvm::StringRef table) {
    logging::fatal() << "source location " << table
                     << " exceeds the uint63 index range\n";
    logging::die();
}

std::optional<std::string> physicalPath(const SourceManager &source_manager,
                                        FileID file_id) {
    auto entry = source_manager.getFileEntryRefForID(file_id);
    if (!entry)
        return std::nullopt;

    return entry->getName().str();
}

} // namespace

std::size_t
LocationTable::LocationHash::operator()(const Location &location) const {
    std::size_t seed = 0;
    seed = hashCombine(seed, location.file);
    seed = hashCombine(seed, location.byte);
    seed = hashCombine(seed, location.line);
    return hashCombine(seed, location.column);
}

std::size_t
LocationTable::LocationsHash::operator()(const Locations &locations) const {
    LocationHash hash;
    auto seed = hash(locations.file_loc);
    return hashCombine(seed, hash(locations.spelling_loc));
}

LocationTable::Index LocationTable::internFile(std::string file_name) {
    if (auto found = file_name_indices_.find(file_name);
        found != file_name_indices_.end())
        return found->second;

    if (file_names_.size() >= MAX_UINT63)
        tableTooLarge("file-name table");

    auto index = static_cast<Index>(file_names_.size());
    file_names_.push_back(std::move(file_name));
    file_name_indices_.emplace(file_names_.back(), index);
    return index;
}

LocationTable::Location LocationTable::project(SourceLocation location) {
    const Location dummy{MAX_UINT63, MAX_UINT63, MAX_UINT63, MAX_UINT63};
    if (location.isInvalid())
        return dummy;

    auto decomposed = source_manager_.getDecomposedLoc(location);
    auto file_id = decomposed.first;
    auto byte = static_cast<Index>(decomposed.second);
    auto path = physicalPath(source_manager_, file_id);
    if (!path)
        return dummy;

    bool invalid_line = false;
    bool invalid_column = false;
    auto line = source_manager_.getLineNumber(file_id, decomposed.second,
                                              &invalid_line);
    auto column = source_manager_.getColumnNumber(file_id, decomposed.second,
                                                  &invalid_column);
    if (invalid_line || invalid_column)
        return dummy;

    // Byte offsets are zero-based; Clang's physical line and column numbers
    // are one-based.
    return {internFile(std::move(*path)), byte, static_cast<Index>(line),
            static_cast<Index>(column)};
}

LocationTable::Index LocationTable::internLocations(Locations locations) {
    if (auto found = location_indices_.find(locations);
        found != location_indices_.end())
        return found->second;

    if (locations_.size() >= MAX_UINT63)
        tableTooLarge("row table");

    auto index = static_cast<Index>(locations_.size());
    locations_.push_back(locations);
    location_indices_.emplace(locations, index);
    return index;
}

std::optional<LocationTable::Index> LocationTable::intern(loc::loc token) {
    if (!token)
        return std::nullopt;

    auto concrete = token->getLoc();
    if (concrete.isInvalid())
        return std::nullopt;

    auto file_location = source_manager_.getFileLoc(concrete);
    auto spelling_location = source_manager_.getSpellingLoc(concrete);
    auto main_file = source_manager_.getMainFileID();
    auto in_main_file = [&](SourceLocation location) {
        return location.isValid() &&
               source_manager_.getFileID(location) == main_file;
    };

    if (!all_files_ && !in_main_file(file_location) &&
        !in_main_file(spelling_location))
        return std::nullopt;

    return internLocations(
        {project(file_location), project(spelling_location)});
}

LocationTable::Guard::Guard(LocationTable *table, CoqPrinter &print,
                            llvm::StringRef ctor, loc::loc token)
    : print_{print} {
    if (!table)
        return;
    if (auto index = table->intern(token)) {
        print_.ctor(ctor);
        print_.output() << "L " << *index << "%uint63" << fmt::nbsp;
        opened_ = true;
    }
}

LocationTable::Guard::~Guard() {
    if (opened_)
        print_.end_ctor();
}

void LocationTable::emit(CoqPrinter &print, const std::string &name) const {
    auto &out = print.output();
    // Avoid a linear nest of let-bindings (quadratic elaboration), and
    // normalize once so Ltac2 can index either array in constant time.
    out << fmt::line << "Definition file_names__" << name
        << " : array PrimString.string :=" << fmt::indent << fmt::line
        << "Eval vm_compute in PArray.of_list ";
    print.str("unknown_file") << "%pstring (";
    // Clang's tooling driver absolutizes even relative inputs. Do not
    // encode the current working directory (often a temporary sandbox).
    llvm::SmallString<256> cwd;
    if (!llvm::sys::fs::current_path(cwd))
        cwd.append(llvm::sys::path::get_separator());
    for (const auto &file : file_names_) {
        llvm::StringRef path(file);
        if (!cwd.empty())
            path.consume_front(cwd);
        out << fmt::line;
        print.str(path) << "%pstring ::";
    }
    out << fmt::line << "nil)." << fmt::outdent << fmt::line << fmt::line;
    out << "Definition loc_table__" << name
        << " : array locations :=" << fmt::indent << fmt::line
        << "Eval vm_compute in PArray.of_list dummy_locations (";
    auto emit_location = [&](const Location &location) {
        out << "(Build_location " << location.file << "%uint63" << fmt::nbsp
            << location.byte << "%uint63" << fmt::nbsp << location.line
            << "%uint63" << fmt::nbsp << location.column << "%uint63)";
    };
    for (const auto &locations : locations_) {
        out << fmt::line << "(Build_locations ";
        emit_location(locations.file_loc);
        out << fmt::nbsp;
        emit_location(locations.spelling_loc);
        out << ") ::";
    }
    out << fmt::line << "nil)." << fmt::outdent << fmt::line;
}
