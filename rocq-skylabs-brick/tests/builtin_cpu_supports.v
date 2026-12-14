(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.core_string.
Require Import skylabs.lang.cpp.logic.builtins.
Require Import skylabs.lang.cpp.logic.func.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
bool has_avx2() {
  return __builtin_cpu_supports("avx2");
}
}}.

Section tests.
  Context `{Σ : cpp_logic} {σ : genv} {Hmod : source ⊧ σ}.

  Example cpu_supports_known :
    supported.walk.known_builtin "__builtin_cpu_supports"%pstring = true :=
    eq_refl.

  Example cpu_supports_tu_supported :
    check.translation_unit source = check.OK.
  Proof. vm_compute. reflexivity. Qed.

  (** Live translated [__builtin_cpu_supports] declaration in [source] matches
      the exact signature expected by [wp_cpu_supports] / [wp_cpu_supports_literal]. *)
  Example cpu_supports_decl_matches :
    exists f,
      source.(symbols) !! "__builtin_cpu_supports"%cpp_name = Some (Ofunction f) /\
      f.(f_return) = Tbool /\
      (snd <$> f.(f_params)) = [Tptr (Tconst Tchar)] /\
      f.(f_cc) = CC_C /\
      f.(f_arity) = Ar_Definite /\
      f.(f_body) = Some (Builtin "__builtin_cpu_supports"%pstring).
  Proof.
    eexists; repeat split; reflexivity.
  Qed.

  Example cpu_supports_literal_call (p : ptr) (q : Qp) (s : literal_string.t)
      (Q : val -> epred) :
    □ (Forall t : Qp,
         (p |-> string_bytesR char_type.Cchar (cQp.const t) s ={top}=∗ emp)) **
    p |-> string_bytesR char_type.Cchar (cQp.const q) s **
    Q (Vbool (cpu_supports_feature s))
    |-- wp_builtin "__builtin_cpu_supports" "bool(const char*)"%cpp_type
          [Vptr p] Q.
  Proof.
    exact: wp_cpu_supports_literal.
  Qed.

  (** Repeated queries of the same feature string return the exact same
      boolean because [wp_cpu_supports] is tied to [cpu_supports_feature s]. *)
  Example cpu_supports_deterministic (p : ptr) (q : cQp.t) (s : literal_string.t)
      (Q : bool -> bool -> epred) :
    p |-> string_bytesR char_type.Cchar q s **
    (Forall b : bool,
       p |-> string_bytesR char_type.Cchar q s -* Q b b)
    |-- wp_builtin "__builtin_cpu_supports" "bool(const char*)"%cpp_type
          [Vptr p] (fun v1 =>
            wp_builtin "__builtin_cpu_supports" "bool(const char*)"%cpp_type
              [Vptr p] (fun v2 =>
                Exists b1 b2 : bool,
                  [| v1 = Vbool b1 /\ v2 = Vbool b2 |] ** Q b1 b2)).
  Proof.
    iIntros "(Hs & HQ)".
    iApply wp_cpu_supports. iFrame "Hs". iIntros "Hs".
    iApply wp_cpu_supports. iFrame "Hs". iIntros "Hs".
    iExists (cpu_supports_feature s), (cpu_supports_feature s).
    iSplit; [done|].
    iApply ("HQ" with "Hs").
  Qed.

  (** A branch guarded by [__builtin_cpu_supports(s)] discharges an ISA-gated
      callee precondition [cpu_supports_feature s = true] on the [true] arm. *)
  Example cpu_supports_gates_isa_dispatch (p : ptr) (q : cQp.t)
      (s : literal_string.t) (P Q : epred) :
    p |-> string_bytesR char_type.Cchar q s **
    ([| cpu_supports_feature s = true |] -*
       p |-> string_bytesR char_type.Cchar q s -* P) **
    ([| cpu_supports_feature s = false |] -*
       p |-> string_bytesR char_type.Cchar q s -* Q)
    |-- wp_builtin "__builtin_cpu_supports" "bool(const char*)"%cpp_type
          [Vptr p] (fun v =>
            Exists b : bool, [| v = Vbool b |] ** if b then P else Q).
  Proof.
    iIntros "(Hs & HP & HQ)".
    iApply wp_cpu_supports. iFrame "Hs". iIntros "Hs".
    iExists (cpu_supports_feature s). iSplit; [done|].
    destruct (cpu_supports_feature s) eqn:Hf.
    - iApply ("HP" with "[//] Hs").
    - iApply ("HQ" with "[//] Hs").
  Qed.

  (** Verify the translated [__builtin_cpu_supports] builtin symbol from [source]
      at the [wp_func] level via [wp_cpu_supports_literal], exposing
      [cpu_supports_feature s]. *)
  Example cpu_supports_wp_func_from_source (arg p : ptr) (qa : cQp.t) (q : Qp)
      (s : literal_string.t) (Q : ptr -> epred) :
    exists f,
      source.(symbols) !! "__builtin_cpu_supports"%cpp_name = Some (Ofunction f) /\
      (arg |-> primR (Tptr Tchar) qa (Vptr p) **
       □ (Forall t : Qp,
            (p |-> string_bytesR char_type.Cchar (cQp.const t) s ={top}=∗ emp)) **
       p |-> string_bytesR char_type.Cchar (cQp.const q) s **
       (Forall res : ptr,
          arg |-> primR (Tptr Tchar) qa (Vptr p) -*
          res |-> primR Tbool 1$m (Vbool (cpu_supports_feature s)) -* Q res)
       |-- wp_func source f [arg] Q).
  Proof.
    destruct cpu_supports_decl_matches as (f & Hsym & Hret & Hparams & Hcc & Har & Hbody).
    exists f. split; first exact Hsym.
    rewrite wp_func.unlock Hbody /wp_builtin_func /read_args /=.
    change (List.map snd (f_params f)) with (snd <$> f_params f).
    rewrite Hret Hparams Hcc Har /=.
    iIntros "(Harg & #Hret & Hs & HQ) !>".
    iExists (Vptr p). iSplit.
    - iExists qa. rewrite /to_heap_type /=. iSplitL "Harg"; [iExact "Harg" | done].
    - iApply wp_cpu_supports_literal. iFrame "Hret Hs".
      iIntros (res) "Hres !>". rewrite /to_heap_type /=. iApply ("HQ" $! res with "Harg Hres").
  Qed.
End tests.
