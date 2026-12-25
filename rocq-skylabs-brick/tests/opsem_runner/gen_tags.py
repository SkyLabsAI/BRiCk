#!/usr/bin/env python3
# Copyright (c) 2026 SkyLabs AI, Inc.
# This software is distributed under the terms of the BedRock Open-Source License.
# See the LICENSE-BedRock file in the repository root for details.
"""Write theories/lang/cpp/model/opsem/exec/tags.v. Claude (an AI model of Anthropic) wrote this file.

Run it from the directory rocq-skylabs-brick after a change of the constructors of
Expr, Stmt, Cast, type, VarDecl (syntax/core.v), focus or frame (model/opsem/machine.v).
"""
import re

CPP = 'theories/lang/cpp/'

def ctors(path, start, end, pref):
    out, on = [], False
    for line in open(CPP + path):
        if re.match(start, line):
            on = True
            continue
        if on and re.match(end, line):
            break
        if on:
            m = re.match(r'\| (' + pref + r'[A-Za-z_0-9]*)', line)
            if m:
                out.append(m.group(1))
    return out

def defn(name, ty, cs):
    body = ' |\n     '.join('exact "%s"' % c for c in cs)
    return f'''Definition {name} (x : {ty}) : PrimString.string.
Proof.
  destruct x;
    [> {body} ].
Defined.
'''

HEADER = '''(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Names of the constructors of the AST and of the configurations

Claude (an AI model of Anthropic) wrote this file.

The runner ([run.v]) uses these names to say where the machine stops. Each
function gives the name of the head constructor of its argument. The script
[tests/opsem_runner/gen_tags.py] writes this file: the names are in the order
of the constructors. The proof fails if their number changes, but not if two
constructors change places. *)

Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.model.opsem.machine.

#[local] Open Scope pstring_scope.

'''

core, machine = 'syntax/core.v', 'model/opsem/machine.v'
parts = [
    defn('expr_tag', 'Expr', ctors(core, r'^with Expr', r'^with Stmt', 'E')),
    defn('stmt_tag', 'Stmt', ctors(core, r'^with Stmt', r'^with VarDecl', 'S')),
    defn('cast_tag', 'Cast', ctors(core, r'^with Cast', r'^Inductive temp_param', 'C')),
    defn('type_tag', 'type', ctors(core, r'^with type', r'^with Expr', 'T')),
    defn('vardecl_tag', 'VarDecl', ctors(core, r'^with VarDecl', r'^with BindingDecl', 'D')),
    defn('focus_tag', 'focus', ctors(machine, r'^Inductive focus', r'^Inductive frame', 'F')),
    defn('frame_tag', 'frame', ctors(machine, r'^Inductive frame', r'^Definition cfg', 'KF')),
]
open(CPP + 'model/opsem/exec/tags.v', 'w').write(HEADER + '\n'.join(parts))
