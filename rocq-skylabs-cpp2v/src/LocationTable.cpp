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
#include <algorithm>
#include <limits>
#include <llvm/ADT/SmallString.h>
#include <llvm/Support/CommandLine.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/Path.h>

using namespace clang;

namespace {

// The value of each field of a position that is not valid. It is not related
// to the maximum length of a table.
constexpr LocationTable::Index INVALID_POSITION =
    (std::numeric_limits<LocationTable::Index>::max() >> 1);

// A test uses this option to reach the maximum with a small input.
llvm::cl::opt<LocationTable::Index> MaxEntries(
    "loc-info-max-entries",
    llvm::cl::desc("maximum number of entries in a source location table"),
    llvm::cl::init(LocationTable::MAX_ROCQ_ARRAY), llvm::cl::Hidden);

std::size_t hashCombine(std::size_t seed, LocationTable::Index value) {
    return seed ^ (std::hash<LocationTable::Index>{}(value) +
                   0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
}

[[noreturn]] void tableTooLarge(llvm::StringRef table,
                                LocationTable::Index max_entries) {
    logging::fatal() << "the source location " << table
                     << " is full (maximum: " << max_entries
                     << " entries). Select fewer kinds of nodes with "
                        "--loc-info, or use --loc-info=none.\n";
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

// Gives the kind of the nodes that the annotation [ctor] is for.
LocInfoKind kindOf(llvm::StringRef ctor) {
    if (ctor == "SLocInfo")
        return LocInfoKind::Stmt;
    if (ctor == "ELocInfo")
        return LocInfoKind::Expr;
    if (ctor == "DLocInfo" || ctor == "BLocInfo")
        return LocInfoKind::Decl;
    return LocInfoKind::Name;
}

LocationTable::LocationTable(SourceManager &source_manager, LocInfoKinds kinds)
    : source_manager_{source_manager}, kinds_{kinds},
      max_entries_{std::min<Index>(MaxEntries, MAX_ROCQ_ARRAY)} {}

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

    if (file_names_.size() >= max_entries_)
        tableTooLarge("file-name table", max_entries_);

    auto index = static_cast<Index>(file_names_.size());
    file_names_.push_back(std::move(file_name));
    file_name_indices_.emplace(file_names_.back(), index);
    return index;
}

LocationTable::Location LocationTable::project(SourceLocation location) {
    const Location dummy{INVALID_POSITION, INVALID_POSITION, INVALID_POSITION,
                         INVALID_POSITION};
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

    // Byte offsets start at zero. The line numbers and the column numbers of
    // Clang start at one.
    return {internFile(std::move(*path)), byte, static_cast<Index>(line),
            static_cast<Index>(column)};
}

LocationTable::Index LocationTable::internLocations(Locations locations) {
    if (auto found = location_indices_.find(locations);
        found != location_indices_.end())
        return found->second;

    if (locations_.size() >= max_entries_)
        tableTooLarge("row table", max_entries_);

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

    return internLocations(
        {project(file_location), project(spelling_location)});
}

LocationTable::Guard::Guard(LocationTable *table, CoqPrinter &print,
                            llvm::StringRef ctor, loc::loc token)
    : print_{print} {
    if (!table)
        return;
    const auto kind = kindOf(ctor);
    // Do this check before the row is made. Thus the table has no rows that
    // only nodes of other kinds use.
    if (!(table->kinds_ & locInfoBit(kind)))
        return;
    if (auto index = table->intern(token)) {
        // All parts of a name get the position of the name. Thus an
        // annotation on a part of a name gives no new data if the annotation
        // around it has the same row. Do not print such an annotation.
        const bool name_part = kind == LocInfoKind::Name;
        if (name_part && !table->open_rows_.empty() &&
            table->open_rows_.back() == *index)
            return;
        print_.ctor(ctor);
        // The type of the argument gives the scope of the number.
        print_.output() << "L " << *index << fmt::nbsp;
        table->open_rows_.push_back(*index);
        opened_ = table;
    }
}

LocationTable::Guard::~Guard() {
    if (opened_) {
        opened_->open_rows_.pop_back();
        print_.end_ctor();
    }
}

void LocationTable::emit(CoqPrinter &print, const std::string &name) const {
    auto &out = print.output();
    // One list is better than a sequence of let-bindings, because the
    // elaboration of such a sequence is quadratic. vm_compute makes an array,
    // thus Ltac2 reads an entry in constant time.
    out << fmt::line << "Definition file_names__" << name
        << " : array PrimString.string :=" << fmt::indent << fmt::line
        << "Eval vm_compute in PArray.of_list ";
    print.str("unknown_file") << "%pstring (";
    // The tooling driver of Clang makes each input path absolute. The working
    // directory is frequently a temporary sandbox, thus the output must not
    // contain it.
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
        << " : array skylabs.lang.cpp.syntax.locations.locations :=" << fmt::indent << fmt::line
        << "Eval vm_compute in PArray.of_list dummy_locations (";
    auto emit_location = [&](const Location &location) {
        out << "(Build_location " << location.file << fmt::nbsp
            << location.byte << fmt::nbsp << location.line << fmt::nbsp
            << location.column << ")";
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
