Require Import iris.bi.monpred.
Require Import iris.base_logic.lib.iprop.
Require Import skylabs.lang.cpp.semantics.genv.
Require Import skylabs.lang.cpp.algebra.cfrac.
Require Import skylabs.lang.cpp.model.inductive_pointers.
Require Import skylabs.lang.cpp.model.simple_pred.
Require Import skylabs.iris.extra.proofmode.proofmode.
Import PTRS_IMPL SimpleCPP.
Set Default Proof Using "Type*".

Section concrete_model.
  Context {thread_info : biIndex} {Σ : gFunctors}
    {Hlogic : SimpleCPP.cpp_logic thread_info Σ}.
  #[local] Existing Instance Hlogic.
  Context {σ : genv}.

  (** These are alternative descriptions of one full share; they need not
      be disjoint and cannot be combined using separating agreement. *)
  Lemma full_share_agreement ty (p : ptr) v1 v2 :
    <absorb> (p |-> SimpleCPP.tptstoR (σ:=σ) ty 1$m v1) ∧
    <absorb> (p |-> SimpleCPP.tptstoR (σ:=σ) ty 1$m v2) ⊢ ⌜v1 = v2⌝.
  Proof. apply SimpleCPP._at_tptstoR_agree_and. Qed.
End concrete_model.
