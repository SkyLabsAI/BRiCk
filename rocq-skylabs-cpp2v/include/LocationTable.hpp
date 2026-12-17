/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#pragma once

#include "Location.hpp"
#include <cstdint>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace clang {
class SourceManager;
}

namespace llvm {
class StringRef;
}

class CoqPrinter;

/// A value of the option --loc-info. [None] and [All] are not kinds of
/// nodes. The other values are the kinds of nodes that can get an annotation.
enum class LocInfoKind : unsigned {
    None,
    All,
    Stmt,
    Expr,
    Decl,
    Name,
};

/// A set of kinds of nodes. The bit of a kind is [locInfoBit] of that kind.
using LocInfoKinds = unsigned;

constexpr LocInfoKinds locInfoBit(LocInfoKind kind) {
    return 1u << static_cast<unsigned>(kind);
}

constexpr LocInfoKinds LOC_INFO_ALL_KINDS =
    locInfoBit(LocInfoKind::Stmt) | locInfoBit(LocInfoKind::Expr) |
    locInfoBit(LocInfoKind::Decl) | locInfoBit(LocInfoKind::Name);

constexpr LocInfoKinds LOC_INFO_DEFAULT_KINDS =
    locInfoBit(LocInfoKind::Stmt) | locInfoBit(LocInfoKind::Expr) |
    locInfoBit(LocInfoKind::Decl);

class LocationTable final {
public:
    using Index = std::uint64_t;

    /// The maximum length of a Rocq primitive array. Rocq ignores a write at
    /// an index that is not less than this length.
    static constexpr Index MAX_ROCQ_ARRAY = 4194303;

    LocationTable(clang::SourceManager &source_manager, LocInfoKinds kinds);

    std::optional<Index> intern(loc::loc token);
    void emit(CoqPrinter &print, const std::string &name) const;

    class Guard final {
    public:
        Guard(LocationTable *table, CoqPrinter &print, llvm::StringRef ctor,
              loc::loc token);
        ~Guard();

        Guard(const Guard &) = delete;
        Guard &operator=(const Guard &) = delete;

    private:
        CoqPrinter &print_;
        /// The table, if this guard printed an annotation.
        LocationTable *opened_{nullptr};
    };

private:
    struct Location final {
        Index file;
        Index byte;
        Index line;
        Index column;

        bool operator==(const Location &other) const {
            return file == other.file && byte == other.byte &&
                   line == other.line && column == other.column;
        }
    };

    struct Locations final {
        Location file_loc;
        Location spelling_loc;

        bool operator==(const Locations &other) const {
            return file_loc == other.file_loc &&
                   spelling_loc == other.spelling_loc;
        }
    };

    struct LocationHash final {
        std::size_t operator()(const Location &location) const;
    };

    struct LocationsHash final {
        std::size_t operator()(const Locations &locations) const;
    };

    Index internFile(std::string file_name);
    Location project(clang::SourceLocation location);
    Index internLocations(Locations locations);

private:
    clang::SourceManager &source_manager_;
    /// The kinds of nodes that get an annotation.
    const LocInfoKinds kinds_;
    /// The maximum number of entries in each of the two tables.
    const Index max_entries_;
    std::vector<std::string> file_names_;
    std::unordered_map<std::string, Index> file_name_indices_;
    std::vector<Locations> locations_;
    std::unordered_map<Locations, Index, LocationsHash> location_indices_;
    /// The rows of the annotations that are open in the output. The last
    /// entry is the annotation directly around the current node.
    std::vector<Index> open_rows_;
};
