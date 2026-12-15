/*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 */

// On AArch64, <<__builtin_va_list>> is the implicit class <<std::__va_list>>.
// cpp2v prints no member of an implicit class, so BRiCk does not find the
// constructors that the copy and move constructors of [VA] call.
struct VA {
    __builtin_va_list va;
};
