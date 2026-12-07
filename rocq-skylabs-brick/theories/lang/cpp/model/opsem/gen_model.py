#!/usr/bin/env python3
"""Generate model/opsem/expr_model.v and model/opsem/stmt_model.v.

Each generated file implements a BRiCk module type (`Expr` of logic/expr.v,
`Stmt` of logic/stmt.v) with the soundness lemmas `X_sound` of
model/opsem/*_sound.v. The body of the module is the text of the module type,
with these changes:

- `Axiom X : T.` becomes `Lemma X : T. Proof. exact: file.X_sound. Qed.`
  The script finds `X_sound` in model/opsem/*_sound.v. If there is no such
  lemma, the lemma is `Admitted` with a TODO comment.
- `Parameter X : T.` becomes a definition equal to `D.X` (`D` is the declared
  module, `E` or `S`). The soundness lemmas mention `D.X`, thus `X` must be
  convertible with it.
- `Declare Instance X : T.` becomes an instance with the proof `D.X`.
- An opaque definition (`Definition X : T. Proof. ... Qed.`, for example a
  seal) becomes a transparent definition equal to `D.X`, for the same reason.
- An inductive type (`Variant`, `Inductive`, `Record`) moves to a separate
  module type. A module of that type is `D` itself, and the functor includes
  it. Thus the inductive types of the functor are the ones of `D`.

Usage: python3 gen_model.py   (writes both files; run it after a change of
logic/expr.v, logic/stmt.v or of the names of the soundness lemmas)
"""
import glob, os, re

# This script is in model/opsem; the directory lang/cpp is two levels up.
OPSEM = os.path.dirname(os.path.abspath(__file__)) + '/'
CPP = os.path.normpath(OPSEM + '../..') + '/'
LIB = 'skylabs.lang.cpp.model.opsem'
SCRIPT = 'model/opsem/gen_model.py'

# Lemmas that have no soundness lemma, with the reason.
NO_MODEL = {
    'end_provides_storage': 'TODO: a memory axiom, out of scope of the model.',
}

LICENSE = """(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
"""


def strip_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith('(*', i):
            depth += 1; i += 2
        elif s.startswith('*)', i) and depth:
            depth -= 1; i += 2
        else:
            if not depth:
                out.append(s[i])
            i += 1
    return ''.join(out)


def sentences(s):
    """Split Rocq text into sentences. Each sentence keeps the comments and
    the white space before it. A sentence ends at a '.' that a white space
    or the end of the text follows (outside comments and strings)."""
    out, start, depth, i, instr = [], 0, 0, 0, False
    while i < len(s):
        if instr:
            if s[i] == '"':
                instr = False
            i += 1
        elif s.startswith('(*', i):
            depth += 1; i += 2
        elif s.startswith('*)', i) and depth:
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif s[i] == '"':
            instr = True; i += 1
        elif s[i] == '.' and (i + 1 == len(s) or s[i + 1].isspace()) \
                and not s[start:i].strip() == '':
            out.append(s[start:i + 1]); start = i + 1; i += 1
        else:
            i += 1
    out.append(s[start:])
    return out


def split_lead(sent):
    """Split a sentence into its leading comments and white space, and the
    rest."""
    i, depth = 0, 0
    while i < len(sent):
        if sent.startswith('(*', i):
            depth += 1; i += 2
        elif sent.startswith('*)', i) and depth:
            depth -= 1; i += 2
        elif depth or sent[i].isspace():
            i += 1
        else:
            break
    return sent[:i], sent[i:]


def code(sent):
    """The sentence without comments and leading white space."""
    return strip_comments(sent).strip()


def find_sound_lemmas():
    """Map each lemma X_sound of model/opsem/*_sound.v to (file, admitted)."""
    found = {}
    for f in sorted(glob.glob(OPSEM + '*_sound.v')):
        base = os.path.basename(f)[:-2]
        s = strip_comments(open(f).read())
        for m in re.finditer(r'\b(?:Lemma|Theorem) ([\w\']+_sound)\b(.*?)\b(Qed|Admitted|Defined)\.',
                             s, re.S):
            if m.group(1) in found:
                print('warning: %s in %s and %s' % (m.group(1), found[m.group(1)][0], base))
            found.setdefault(m.group(1), (base, m.group(3) == 'Admitted'))
    return found


HEAD_RE = re.compile(r'^((?:#\[[^\]]*\]\s*)*)(\w+(?:\s+Instance)?)\s+([\w\']+)')


def split_type(head):
    """Split the text after the name of a declaration at the first ':' at
    the top level: the binders, and the type."""
    depth = 0
    for k, ch in enumerate(head):
        depth += (ch in '({[') - (ch in ')}]')
        if ch == ':' and depth == 0:
            return head[:k], head[k + 1:]
    return head, ''


def binder_names(c, name):
    """The names of the binders of the definition [c] of [name], for example
    [v] for [Definition name (v : val) : Set.]"""
    head = split_type(c[c.index(name) + len(name):])[0]
    names = []
    for group in re.findall(r'[({]([^:(){}]*)[:)}]', head):
        names += group.split()
    return names


def transform(body, decl_mod, sound):
    """Transform the body of the module type. Return the new body, the text of
    the inductive types, and the lists of proved and admitted lemmas."""
    out, inductives, proved, admitted = [], [], [], []
    sents = sentences(body)
    i = 0
    while i < len(sents):
        sent = sents[i]
        c = code(sent)
        m = HEAD_RE.match(c)
        kw = m.group(2) if m else ''
        name = m.group(3) if m else ''
        if kw == 'Axiom':
            lead, rest = split_lead(sent)
            out.append(lead + rest.replace('Axiom', 'Lemma', 1))
            if name + '_sound' in sound:
                f, adm = sound[name + '_sound']
                out.append('\n    Proof. exact: %s.%s_sound. Qed.' % (f, name))
                (admitted if adm else proved).append((name, f, adm))
            else:
                out.append('\n    Proof.\n      (* %s *)\n    Admitted.' % NO_MODEL[name])
                admitted.append((name, None, True))
        elif kw == 'Parameter':
            lead, rest = split_lead(sent)
            out.append(lead + rest.replace('Parameter', 'Definition', 1))
            out.append('\n    Proof. exact: @%s.%s. Defined.' % (decl_mod, name))
        elif kw == 'Declare Instance':
            # [Instance X binders : T] fails if a binder has the name of a
            # section variable. [Declare Instance] accepts it. Thus the
            # binders move into the type.
            lead, rest = split_lead(sent)
            attrs, after = rest.split('Declare', 1)
            head, ty = split_type(after.split(name, 1)[1])
            binders = head.strip()
            ty = ty.strip()
            if binders:
                ty = 'forall %s, %s' % (binders, ty.rstrip('.').rstrip()) + '.'
            out.append('%s%sInstance %s : %s' % (lead, attrs, name, ty))
            out.append('\n    Proof. exact: @%s.%s. Qed.' % (decl_mod, name))
        elif kw in ('Variant', 'Inductive', 'Record'):
            lead, rest = split_lead(sent)
            out.append(lead.rstrip(' '))
            inductives.append('\n  ' + rest)
        elif kw == 'Definition' and ':=' not in c \
                and i + 1 < len(sents) and code(sents[i + 1]) == 'Proof.':
            # An opaque definition: skip its proof, up to [Qed].
            out.append(sent)
            j = i + 1
            while code(sents[j]) != 'Qed.':
                j += 1
            args = ''.join(' ' + a for a in binder_names(c, name))
            out.append(' Proof. exact: (%s.%s%s). Defined.' % (decl_mod, name, args))
            i = j
        else:
            out.append(sent)
        i += 1
    return ''.join(out), ''.join(inductives), proved, admitted


def generate(src, modtype, declmod, functor, out_name):
    text = open(CPP + 'logic/' + src).read()
    begin = text.index('Module Type %s.' % modtype)
    end = text.index('End %s.' % modtype)
    prefix = text[:begin]
    body = text[begin + len('Module Type %s.' % modtype):end]
    decl_mod = 'skylabs.lang.cpp.logic.%s.%s' % (src[:-2], declmod)

    sound = find_sound_lemmas()
    new_body, inductives, proved, admitted = transform(body, decl_mod, sound)

    requires = [l for l in prefix.splitlines() if l.startswith('Require ')]
    # Local settings of the source file before the module type (for example
    # [Arguments] for parsing), but no definitions.
    local = [l for l in strip_comments(prefix).splitlines() if l.startswith('#[local]')]
    files = sorted(os.path.basename(f)[:-2] for f in glob.glob(OPSEM + '*_sound.v'))
    discrepancies = sorted(n for n, f, adm in admitted if f)
    missing = sorted(n for n, f, adm in admitted if not f)

    header = """
(** * An implementation of the module type [{mt}]

DO NOT EDIT. This file is generated from [logic/{src}] by the script
[{script}].

The functor [{fn}] shows that the module type [{mt}] has an implementation under
the hypotheses [OPSEM_MODEL]. Each axiom [X] of [{mt}] is a lemma here, with
the proof [X_sound] from a file [model/opsem/*_sound.v]. For a form that the
machine does not support, the proof is vacuous: the machine loops (see the
[*_sound.v] files).

Number of lemmas [X_sound] that this file uses and that are admitted: {nd}.
See the [TODO(discrepancy)] comments in the [*_sound.v] files. The lemmas
are: {disc}.
Number of lemmas of this file that are admitted because they have no
soundness lemma: {nm}. The lemmas are: {miss}.

The text of the module type changes as follows:
- Each parameter, instance and opaque definition of [{mt}] is equal to the one
  of the declared module [{dm}]. The lemmas [X_sound] mention the definitions
  of [{dm}]. Thus the definitions of [{fn}] must be convertible with them.
- The inductive types of [{mt}] are in the module type [{mt}_inductives]. The
  functor includes them from [{dm}], for the same reason. *)
""".format(mt=modtype, src=src, script=SCRIPT, fn=functor, dm=declmod,
           nd=len(discrepancies), disc=', '.join('[%s]' % n for n in discrepancies) or 'none',
           nm=len(missing), miss=', '.join('[%s]' % n for n in missing) or 'none')

    out = [LICENSE, header, '\n']
    out += [l + '\n' for l in requires]
    out.append('Require Import skylabs.lang.cpp.logic.%s.\n' % src[:-2])
    out.append('Require Import %s.model_sig.\n' % LIB)
    out += ['Require %s.%s.\n' % (LIB, f) for f in files]
    out.append('\n')
    out += [l + '\n' for l in local]
    out.append('\nModule Type %s_inductives.%s\nEnd %s_inductives.\n'
               % (modtype, inductives.rstrip(), modtype))
    # An application of a functor keeps the inductive types of its argument.
    # (An opaque ascription [: T] gives new inductive types.)
    out.append('\nModule %s_inductives_of (X : %s_inductives).\n  Include X.\nEnd %s_inductives_of.\n'
               % (modtype, modtype, modtype))
    out.append('\nModule %s_inductives_impl := %s_inductives_of %s.\n'
               % (modtype, modtype, decl_mod))
    out.append('\nModule %s (M : OPSEM_MODEL) : %s.\n' % (functor, modtype))
    out.append('  Import M.\n  Include %s_inductives_impl.\n' % modtype)
    out.append(new_body)
    out.append('End %s.\n' % functor)
    open(OPSEM + out_name, 'w').write(''.join(out))
    print('%s: %d lemmas from X_sound (%d of them admitted there), %d admitted here (%s)'
          % (out_name, len(proved) + len(discrepancies), len(discrepancies),
             len(missing), ', '.join(missing)))


if __name__ == '__main__':
    generate('stmt.v', 'Stmt', 'S', 'StmtModel', 'stmt_model.v')
    generate('expr.v', 'Expr', 'E', 'ExprModel', 'expr_model.v')
