(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Adequacy of the model

A proof in the program logic of BRiCk shows that the abstract machine of
[machine.v] cannot get stuck, and that each result satisfies the
postcondition. Undefined behavior is a stuck configuration of the machine.
Thus a verified program has no undefined behavior that the machine detects.

The machine has two variants ([MachineVariant] in [machine.v]). All
definitions and theorems of this file are about the incomplete machine
([incomplete_machine], [complete = false]): no term of this file gives the
variant, thus each term takes the default instance. No theorem is about the
complete machine ([complete_machine], [complete = true]). Adequacy for the
complete machine needs these changes:

- A premise that the program is well typed. The complete machine has no
  loop at an AST that is not well typed: it stops ([Aunsupported]).
- A statement of safety that permits the stop [Aunsupported], or a premise
  that excludes each gap that the complete machine does not model yet. That
  stop has no step and is not a result, but it is not undefined behavior.
- Laws of the memory for the steps that the incomplete machine can replace
  with a loop ([or_incomplete]): [StateInterp] must give a step of the
  memory there.
- For each gap that only the complete machine models ([Adiff]), a sound rule
  of the logic for the behavior of the complete machine.

The limits of the statement for the incomplete machine are:

- A gap of the machine (C++ behavior that the machine does not
  model, an AST that is not well typed, a state that the machine does not
  expect) is a silent loop ([Aloop]). A loop is safe, thus the theorems say
  nothing about a run that gets to a gap. The definitions [Agap], [Fgap],
  [Adiff], [Atyped] and [or_incomplete] of [machine.v] mark each gap.
- The arithmetic operators are the relations [eval_unop] and
  [eval_binop_pure] of BRiCk and the relation [mem_binop] of the memory. An
  operation without a result is stuck. Thus arithmetic undefined behavior
  (for example, signed overflow) is detected only as far as these relations
  have no result for it. These relations are in the trusted base.
- The machine does not detect unsequenced side effects on one memory
  location ([intro.execution]/10 of the C++ draft). The machine runs the
  operands of an operator in each order, and [nd_seq] of BRiCk asks for a
  proof for each order, but neither one rejects <<(x = 1) + (x = 2)>>.
- A load of an indeterminate value is stuck only at the types of
  [init_checked]. At an enumeration type or a member pointer type, BRiCk
  cannot show that a well-typed value is not [Vundef].
- The memory is abstract ([MachineMem]). The laws of [StateInterp] connect
  it to the logic. This file has no instance of [StateInterp].
- The machine does not detect a member function call on an object after
  the end of its lifetime, for example <<s.~S(); s.f();>>
  ([basic.life]/7.2 and /8.2 of the C++ draft). The rules of BRiCk accept
  such a call: [read_arrow] asks only for [reference_to], which is
  persistent, and the callee can have a specification that does not use
  the object. The relation [mem_ref] has the same limit. An access to a
  member after the destructor is stuck: the destructor takes the
  points-to predicates of the members.
- The laws of [StateInterp] give only lower bounds for the relations of the
  memory. For example, [mem_interp_binop] says that [mem_binop] has each
  result that the logic can prove, and [mem_interp_ref] says the same for
  [mem_ref]. No law says where these relations have no result. Thus
  "pointer arithmetic out of bounds is stuck" and "a call through a null
  pointer is stuck" are properties of an instance of the memory. The same
  is true for [eval_binop_pure] at pointer operands; the model of
  [model/operator_pure.v] has no result there
  ([eval_binop_pure_nonptr_args]).
- The model of [wp_builtin] is [True] ([wp_builtin_m] of [wp_model.v]).
  Thus the model has each axiom of the form [P |-- wp_builtin ...], and the
  check [BuiltinsModel <: BUILTINS_SIG] ([wpe_model.v]) is no evidence for
  the specifications of the builtin functions. The machine loops on a
  function whose body is a builtin ([enter_code] of [machine.v], and the
  lemma [_at_func_atR_ok] of [func_sound.v]). Thus the theorems say nothing
  about a run after a call of a builtin function, for example
  <<__builtin_unreachable>>, <<std::move>> or <<__builtin_expect>>.
- The machine loops on an assembly block, and the model of [wp_asm] is
  [True] ([asm_sound.v]). Thus the theorems say nothing about a run after an
  assembly block.

This is the port of [model_adequacy] and [call_adequacy] from
[BRiCk/Model/Adequacy.lean] of brick-lean.

BRiCk gives [cpp_logic] as an abstract class ([cppPreG] is a parameter of
[logic/mpred.v]). Thus the theorems cannot allocate the ghost state of the
logic. They take a premise that does this allocation: for each [invGS], the
premise gives a [cpp_logic] instance on that [invGS], a state interpretation
for the initial memory, and the proof in the logic. An instance of the model
(for example for [model/simple_pred.v]) must supply this allocation. *)

Require Import iris.program_logic.adequacy.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.errors.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.compile.
Require Import skylabs.lang.cpp.model.opsem.sound_base.
Require Import skylabs.lang.cpp.model.opsem.func_sound.

#[local] Set Printing Coercions.

(** ** Safety of the machine, without Iris *)

Section safe.
  Context {MM : MachineMem} (σ : genv).

  (** One step of the machine, as a relation on pairs. *)
  Definition mstep_rel (x y : cfg * mem) : Prop := mstep σ x.1 x.2 y.1 y.2.

  (** [safe c m φ]: no run of [c] from the memory [m] gets stuck, and each
      result satisfies [φ]. *)
  Definition safe (c : cfg) (m : mem) (φ : res -> Prop) : Prop :=
    forall c' m', rtc mstep_rel (c, m) (c', m') ->
      match cfg_to_res c' with
      | Some r => φ r
      | None => exists c'' m'', mstep σ c' m' c'' m''
      end.

  Lemma msteps_erased x y :
    rtc mstep_rel x y ->
    rtc (language.erased_step (Λ:=cpp_lang σ)) ([x.1], x.2) ([y.1], y.2).
  Proof.
    induction 1 as [|[c m] [c1 m1] z Hs _ IH]; first done.
    eapply rtc_l; last exact: IH. exists nil.
    by apply: (language.step_atomic c m c1 m1 nil nil nil).
  Qed.

  Lemma adequate_safe c m φ :
    adequate (Λ:=cpp_lang σ) NotStuck c m (fun r _ => φ r) -> safe c m φ.
  Proof.
    move=> [Hres Hns] c' m' /msteps_erased /= Hsteps.
    destruct (cfg_to_res c') as [r|] eqn:Hr.
    - apply (Hres nil m' r).
      have -> : @language.of_val (cpp_lang σ) r = c'; last done.
      exact: (@language.of_to_val (cpp_lang σ)).
    - have [|[r' Hr']|Hred] := Hns [c'] m' c' eq_refl Hsteps.
      + by apply list_elem_of_singleton.
      + by rewrite /= Hr in Hr'.
      + destruct Hred as (κ & c'' & m'' & efs & _ & _ & Hs). by exists c'', m''.
  Qed.
End safe.

Section adequacy.
  Context {thread_info : biIndex} {Σ : gFunctors} `{!invGpreS Σ}.
  Context {MM : MachineMem} (σ : genv).

  #[local] Set Default Proof Using "Type*".

  (** Adequacy of the model. The premise gives, for each [invGS], a
      [cpp_logic] instance on it, the state interpretation of the initial
      memory [m], and a proof of [WPm c] at an index [i]. *)
  Theorem model_adequacy (c : cfg) (m : mem) (φ : res -> Prop) :
    (forall Hinv : invGS Σ,
        ⊢ |={⊤}=> ∃ (CL : cpp_logic thread_info Σ) (SI : StateInterp σ) (i : thread_info),
            ⌜@cpp_has_inv thread_info Σ CL = Hinv⌝ ∗
            mem_interp m ∗
            (WPm c (fun r => ⌜φ r⌝)%I) i) ->
    safe σ c m φ.
  Proof.
    move=> H. apply adequate_safe. apply: (wp_adequacy Σ (cpp_lang σ)).
    move=> Hinv κs. iMod (H Hinv) as (CL SI i) "(%Heq & Hm & W)". subst Hinv.
    iModIntro. iExists (fun m _ => mem_interp m), (fun _ => True%I).
    iFrame "Hm". rewrite /WPm monPred_at_embed. iExact "W".
  Qed.

  (** A result of the machine is a value: its weakest precondition is its
      postcondition. *)
  Lemma mwp_value `{!cpp_logic thread_info Σ} {SI : StateInterp σ} r (Φ : res -> iProp Σ) :
    ⎡ Φ r ⎤ ⊢ WPm (Fret r, nil) Φ.
  Proof.
    rewrite /WPm. iIntros "H !>".
    by iApply (@iris.program_logic.weakestpre.wp_value' _ (cpp_lang σ) Σ opsem_irisGS _ _ _ r).
  Qed.
End adequacy.

(** ** Adequacy for the weakest preconditions of BRiCk

The theorems of this part are for a memory of the machine ([Mem]) and for an
instance of the program logic whose weakest preconditions are the model
([Env], see [opsem_env.v]). The state interpretation is the one of [Mem]. *)

Module Type adequacy_F (Import Mem : OPSEM_MEM) (Import Env : OPSEM_ENV Mem)
    (Import func_sound : func_sound_F Mem Env).
Import Env.WPE Env.const Env.builtins Env.cptr Env.destroy Env.initializers Env.call Env.func Env.atomics Env.E Env.S Env.E__newdelete Env.E__bitfield.

Section adequacy.
  Context {thread_info : biIndex} {Σ : gFunctors} `{!invGpreS Σ}.
  Context (σ : genv).

  #[local] Set Default Proof Using "Type*".

  (** The model of [wp_fptr] runs a call on the empty stack. *)
  Lemma wp_fptr_run `{!cpp_logic thread_info Σ} ft p args (ψ : ptr -> Prop) :
    wp_fptr ft p args (fun pr => [| ψ pr |])
    ⊢ WPm (Fcall ft p args, nil) (fun r => ⌜exists pr, r = Robj pr /\ ψ pr⌝)%I.
  Proof.
    rewrite wp_fptr_unseal /wp_fptr_m. iIntros ">[_ H]". iApply "H".
    iIntros (pr) "%Hψ". iApply mwp_value. iPureIntro. by eauto.
  Qed.

  (** Adequacy for code with a proof of [wp_fptr]: the call of the code at
      [p] with the arguments [args] is safe, and the result object [pr]
      satisfies [ψ]. *)
  Theorem fptr_adequacy ft (p : ptr) (args : list ptr) (m : mem) (ψ : ptr -> Prop) :
    (forall Hinv : invGS Σ,
        ⊢ |={⊤}=> ∃ (CL : cpp_logic thread_info Σ) (i : thread_info),
            ⌜@cpp_has_inv thread_info Σ CL = Hinv⌝ ∗
            mem_interp m ∗
            (wp_fptr ft p args (fun pr => [| ψ pr |])) i) ->
    safe σ (Fcall ft p args, nil) m (fun r => exists pr, r = Robj pr /\ ψ pr).
  Proof.
    move=> H. apply model_adequacy => Hinv.
    iMod (H Hinv) as (CL i) "(%Heq & Hm & W)". iModIntro.
    iExists CL, (SI σ), i. iFrame "Hm". iSplit; first done.
    iApply (monPred_in_entails _ _ (wp_fptr_run ft p args ψ) i with "W").
  Qed.

  (** Adequacy for a verified function (the port of [call_adequacy]). Let
      the code of [f] be at [p]. A proof of [wp_func tu f args] with a pure
      postcondition [ψ], for a translation unit [tu] of the program, shows
      that the call is safe and that the result object satisfies [ψ]. *)
  Theorem call_adequacy tu (f : Func) (p : ptr) (args : list ptr) (m : mem)
      (ψ : ptr -> Prop) :
    tu ⊧ σ ->
    (forall Hinv : invGS Σ,
        ⊢ |={⊤}=> ∃ (CL : cpp_logic thread_info Σ) (i : thread_info),
            ⌜@cpp_has_inv thread_info Σ CL = Hinv⌝ ∗
            mem_interp m ∗
            (p |-> func_atR f ∗ wp_func tu f args (fun pr => [| ψ pr |])) i) ->
    safe σ (Fcall (type_of_value (Ofunction f)) p args, nil) m
      (fun r => exists pr, r = Robj pr /\ ψ pr).
  Proof.
    move=> Hmod H. apply fptr_adequacy => Hinv.
    iMod (H Hinv) as (CL i) "(%Heq & Hm & W)". iModIntro.
    iExists CL, i. iFrame "Hm". iSplit; first done.
    have Hok : p |-> func_atR f ∗ wp_func tu f args (fun pr => [| ψ pr |])
        ⊢ wp_fptr (type_of_value (Ofunction f)) p args (fun pr => [| ψ pr |]).
    { iIntros "[C W]". by iApply (_at_func_atR_ok tu Hmod f p with "C W"). }
    iApply (monPred_in_entails _ _ Hok i with "W").
  Qed.
End adequacy.

End adequacy_F.
