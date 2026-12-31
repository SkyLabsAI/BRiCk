(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Import iris.bi.bi.
Require Import skylabs.lang.cpp.specs.classy.
Require Import skylabs.lang.cpp.specs.wp_spec_compat.

Section test.
  Context {PROP : bi}.

  Inductive small_post : Type :=
  | ret (P : PROP)
  | exists_small (T : Set) (k : T -> small_post).

  #[local] Instance small_WithPost : WithPost PROP small_post unit :=
    {| post_car := small_post
     ; start_post p := p
     ; post_with T k _ _ := exists_small T k
     ; post_ret _ P := ret P |}.

  Example small_binder (P : nat -> PROP) :
    ((\post{(x : nat)}[tt] P x) : small_post) = exists_small nat (fun x => ret (P x)).
  Proof. reflexivity. Qed.

  Example small_void (P : PROP) : ((\post P) : small_post) = ret P.
  Proof. reflexivity. Qed.

  Definition full_binder (T : Type@{universes.Quant}) (P : T -> PROP) : WpSpec PROP unit unit :=
    \post{(x : T)}[tt] P x.

  Definition full_void (P : PROP) : WpSpec PROP unit unit := \post P.
End test.
