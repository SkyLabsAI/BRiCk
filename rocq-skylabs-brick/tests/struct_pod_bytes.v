(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.arith.z_to_bytes.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.layout.
Require Import skylabs.lang.cpp.model.simple_pred.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
#include <cstddef>

struct PublicPod {
  int x;
  unsigned char y;
};

class PrivatePod {
  int x;
  unsigned char y;
};

struct EmptyPod {};

struct WithConst {
  const int x;
};

struct WithBool {
  bool b;
};

// Derived-class tail-padding regressions (Itanium ABI):
// PublicPod is POD-for-the-purpose-of-layout (dsize == sizeof == 8), so its
// tail padding is NOT reused by derived classes or [[no_unique_address]].
// PrivatePod is C++11 std::is_pod but has private members (dsize == 5 < 8),
// so its tail padding IS reused.
struct DerivedFromPublic : PublicPod {
  unsigned char z;
};
static_assert(sizeof(PublicPod) == 8);
static_assert(sizeof(DerivedFromPublic) == 12);

struct DerivedFromPrivate : PrivatePod {
  unsigned char z;
};
static_assert(sizeof(PrivatePod) == 8);
static_assert(sizeof(DerivedFromPrivate) == 8);

struct WithNuaPublic {
  [[no_unique_address]] PublicPod p;
  unsigned char z;
};
static_assert(sizeof(WithNuaPublic) == 12);
static_assert(offsetof(WithNuaPublic, z) == 8);

struct WithNuaPrivate {
  [[no_unique_address]] PrivatePod p;
  unsigned char z;
};
static_assert(sizeof(WithNuaPrivate) == 8);
static_assert(offsetof(WithNuaPrivate, z) == 5);

void force_emit(
    PublicPod *, PrivatePod *, EmptyPod *, WithConst *, WithBool *,
    DerivedFromPublic *, DerivedFromPrivate *,
    WithNuaPublic *, WithNuaPrivate *) {}
}}.

Section tests.
  Context `{Σ : cpp_logic} {σ : genv} {Hmod : source ⊧ σ}.

  Example public_pod_layout :
    exists st, source.(types) !! "PublicPod"%cpp_name = Some (Gstruct st) /\
               st.(s_layout) = POD /\ st.(s_size) = 8%N.
  Proof.
    eexists; repeat split; reflexivity.
  Qed.

  (** C++11 [std::is_pod] class with private members has reusable tail padding
      ([dsize = 5 < sizeof = 8] on Itanium ABI), so [cpp2v] emits [Standard]
      rather than [POD]. *)
  Example private_pod_not_pod_layout :
    exists st, source.(types) !! "PrivatePod"%cpp_name = Some (Gstruct st) /\
               st.(s_layout) = Standard /\ st.(s_size) = 8%N.
  Proof.
    eexists; repeat split; reflexivity.
  Qed.

  (** Derived and [[no_unique_address]] regressions confirm the sizes/offsets
      emitted by [cpp2v] match the Itanium ABI tail-padding reuse boundary. *)
  Example derived_and_nua_layouts :
    (exists st, source.(types) !! "DerivedFromPublic"%cpp_name = Some (Gstruct st) /\
                st.(s_size) = 12%N) /\
    (exists st, source.(types) !! "DerivedFromPrivate"%cpp_name = Some (Gstruct st) /\
                st.(s_size) = 8%N) /\
    (exists st, source.(types) !! "WithNuaPublic"%cpp_name = Some (Gstruct st) /\
                st.(s_size) = 12%N) /\
    (exists st, source.(types) !! "WithNuaPrivate"%cpp_name = Some (Gstruct st) /\
                st.(s_size) = 8%N).
  Proof.
    repeat split; eexists; repeat split; reflexivity.
  Qed.

  (** Negative checks for [pod_int_byte_field_type]: types with invalid bit
      patterns, pointer provenance, const/volatile qualifiers, or zero-length
      arrays are rejected from writable byte reinterpretation. *)
  Example pod_int_rejects_const :
    pod_int_byte_field_type (Tconst Tint) = false := eq_refl.
  Example pod_int_rejects_zero_array :
    pod_int_byte_field_type (Tarray Tuchar 0) = false := eq_refl.
  Example pod_int_rejects_bool :
    pod_int_byte_field_type Tbool = false := eq_refl.
  Example pod_int_rejects_ptr :
    pod_int_byte_field_type (Tptr Tint) = false := eq_refl.
  Example pod_int_rejects_nullptr :
    pod_int_byte_field_type Tnullptr = false := eq_refl.
  Example pod_int_rejects_member_ptr :
    pod_int_byte_field_type (Tmember_pointer (Tnamed "PublicPod"%cpp_name) Tint) = false := eq_refl.
  Example pod_int_rejects_enum :
    pod_int_byte_field_type (Tenum "E"%cpp_name) = false := eq_refl.
  Example pod_int_rejects_float :
    pod_int_byte_field_type Tfloat = false := eq_refl.

  (** [pod_byte_field_type] still accepts [bool] / pointers for the
      representation-preserving [struct_pod_raws_wand], while still rejecting
      [const] and zero-length arrays. *)
  Example with_const_rejected :
    pod_byte_field_type (Tconst Tint) = false := eq_refl.
  Example zero_array_rejected :
    pod_byte_field_type (Tarray Tuchar 0) = false := eq_refl.
  Example with_bool_accepted_raws :
    pod_byte_field_type Tbool = true := eq_refl.

  (** Writable byte view on [PublicPod]: exposes [bytesR] and restores typed
      fields from any valid concrete byte list (or all-[uninitR]). *)
  Example public_pod_bytes_wand :
    let fieldsR : Rep :=
      _field "PublicPod::x"%cpp_name |-> anyR Tint 1$m **
      _field "PublicPod::y"%cpp_name |-> anyR Tuchar 1$m in
    let bytesR : Rep :=
      arrayR Tuchar (fun _ : unit => anyR Tuchar 1$m) (replicate 8 ()) in
    let valid_bytesR : Rep :=
      (Exists bs : list N,
         [| List.length bs = 8%nat /\
            List.Forall (fun b => has_type_prop (σ:=σ) (Vn b) Tuchar) bs |] **
         arrayR Tuchar (fun b => primR Tuchar 1$m (Vn b)) bs) \\//
      arrayR Tuchar (fun _ : unit => uninitR Tuchar 1$m) (replicate 8 ()) in
    structR "PublicPod"%cpp_name 1$m ** fieldsR
    |-- type_ptrR (Tnamed "PublicPod"%cpp_name) ** bytesR **
        (valid_bytesR -* structR "PublicPod"%cpp_name 1$m ** fieldsR).
  Proof using Hmod.
    have Hst : exists st, source.(types) !! "PublicPod"%cpp_name = Some (Gstruct st) /\
               st.(s_layout) = POD /\ st.(s_bases) = [] /\ st.(s_virtuals) = [] /\
               st.(s_size) = 8%N /\
               (fun m => (m.(mem_name), m.(mem_type))) <$> st.(s_fields) =
                 [(Nid "x"%pstring, Tint); (Nid "y"%pstring, Tuchar)].
    { eexists; repeat split; reflexivity. }
    destruct Hst as (st & Hst & Hpod & Hbases & Hvirt & Hsz & Hfields).
    have Hg : glob_def σ "PublicPod"%cpp_name = Some (Gstruct st).
    { exact: (glob_def_genv_compat_struct st Hst). }
    have Hsz' : size_of σ (Tnamed "PublicPod"%cpp_name) = Some 8%N.
    { rewrite /= Hg /= Hsz //. }
    destruct (s_fields st) as [|m1 [|m2 [|m3 ms]]] eqn:Hfs; try discriminate.
    inversion Hfields as [[Hn1 Ht1 Hn2 Ht2]].
    have Hw := struct_pod_bytes_wand "PublicPod"%cpp_name st 8%N Hg Hsz'
      ltac:(lia) Hpod Hbases Hvirt ltac:(rewrite Hfs; discriminate).
    have Hf : List.Forall (fun m =>
      pod_int_byte_field_type m.(mem_type) = true /\
      exists msz, size_of σ m.(mem_type) = Some msz /\ (0 < msz)%N) st.(s_fields).
    { rewrite Hfs. constructor.
      - rewrite Ht1. split; [reflexivity | exists 4%N; split; [exact (size_of_int _ _) | lia]].
      - constructor; [|constructor].
        rewrite Ht2. split; [reflexivity | exists 1%N; split; [exact (size_of_int _ _) | lia]]. }
    specialize (Hw Hf).
    rewrite Hfs /= Hn1 Ht1 Hn2 Ht2 right_id in Hw.
    rewrite /= Hn1 Ht1 Hn2 Ht2.
    exact Hw.
  Qed.

  (** Representation-preserving raw view on [WithBool] at arbitrary fraction [q]:
      restoration demands the exact same raw bytes [rs]. *)
  Example with_bool_raws_wand q :
    let fieldsR : Rep :=
      _field "WithBool::b"%cpp_name |-> anyR Tbool q in
    structR "WithBool"%cpp_name q ** fieldsR
    |-- type_ptrR (Tnamed "WithBool"%cpp_name) **
        Exists rs : list raw_byte,
          [| List.length rs = 1%nat |] **
          rawsR q rs **
          (rawsR q rs -* structR "WithBool"%cpp_name q ** fieldsR).
  Proof using Hmod.
    have Hst : exists st, source.(types) !! "WithBool"%cpp_name = Some (Gstruct st) /\
               st.(s_layout) = POD /\ st.(s_bases) = [] /\ st.(s_virtuals) = [] /\
               st.(s_size) = 1%N /\
               (fun m => (m.(mem_name), m.(mem_type))) <$> st.(s_fields) =
                 [(Nid "b"%pstring, Tbool)].
    { eexists; repeat split; reflexivity. }
    destruct Hst as (st & Hst & Hpod & Hbases & Hvirt & Hsz & Hfields).
    have Hg : glob_def σ "WithBool"%cpp_name = Some (Gstruct st).
    { exact: (glob_def_genv_compat_struct st Hst). }
    have Hsz' : size_of σ (Tnamed "WithBool"%cpp_name) = Some 1%N.
    { rewrite /= Hg /= Hsz //. }
    destruct (s_fields st) as [|m1 [|m2 ms]] eqn:Hfs; try discriminate.
    inversion Hfields as [[Hn1 Ht1]].
    have Hw := struct_pod_raws_wand "WithBool"%cpp_name st 1%N q Hg Hsz'
      ltac:(lia) Hpod Hbases Hvirt ltac:(rewrite Hfs; discriminate).
    have Hf : List.Forall (fun m =>
      pod_byte_field_type m.(mem_type) = true /\
      exists msz, size_of σ m.(mem_type) = Some msz /\ (0 < msz)%N) st.(s_fields).
    { rewrite Hfs. constructor; [|constructor].
      rewrite Ht1. split; [reflexivity | exists 1%N; split; [reflexivity | lia]]. }
    specialize (Hw Hf).
    cbv zeta. iIntros "[Hs Hf]".
    iDestruct (Hw with "[Hs Hf]") as "($ & %rs & %Hlen & Hr & Hback)".
    { rewrite Hfs /= Hn1 Ht1. iFrame "Hs Hf". }
    iExists rs. iFrame (Hlen) "Hr".
    iIntros "Hr".
    iDestruct ("Hback" with "Hr") as "[Hs Hf]".
    rewrite Hfs /= Hn1 Ht1. iDestruct "Hf" as "[Hf _]". iFrame "Hs Hf".
  Qed.
End tests.

(** Model-level validation against [SimpleCPP.pure_encodes]:
    1. Invalid [bool] representation [[Rval 2]] has no [Tbool] encoding.
    2. Partially initialized bytes [[Rval 0; Rundef; Rundef; Rundef]] have no
       [Tint] encoding.
    3. Every concrete in-range byte list of length [bytesNat sz] encodes a
       valid [Vint] at [Tnum sz sgn] (and every all-[Rundef] list encodes
       [Vundef]), justifying [struct_pod_bytes_wand]'s [valid_bytesR] wand. *)
Section simple_model_validation.
  Context {thread_info : biIndex} {Σ : gFunctors}
    {Hlogic : SimpleCPP.cpp_logic thread_info Σ} {σ : genv}.

  Example simple_bool_rejects_byte_2 v :
    ~ SimpleCPP.pure_encodes (σ:=σ) Tbool v [SimpleCPP.Rval 2%N].
  Proof.
    rewrite /SimpleCPP.pure_encodes /SimpleCPP.encoding_type /=.
    destruct v; repeat case_decide; intro Henc; try discriminate; exact Henc.
  Qed.

  Example simple_int_rejects_partial_init v :
    ~ SimpleCPP.pure_encodes (σ:=σ) Tint v
        [SimpleCPP.Rval 0%N; SimpleCPP.Rundef; SimpleCPP.Rundef; SimpleCPP.Rundef].
  Proof.
    rewrite /SimpleCPP.pure_encodes /SimpleCPP.encoding_type /=.
    intros Henc. destruct v; try contradiction.
    - destruct Henc as [_ Heq].
      rewrite /SimpleCPP.Z_to_bytes in Heq.
      destruct (_Z_to_bytes _ _ _ _) as [|b0 [|b1 bs']]; simpl in Heq; discriminate.
    - rewrite /SimpleCPP.pure_encodes_undef in Henc.
      destruct (bitsize.bytesNat _); simpl in Henc; discriminate.
  Qed.

  Example simple_int_decodes_all_concrete_bytes sz sgn (bs : list N) :
    List.length bs = int_rank.bytesNat sz ->
    List.Forall (fun b => (b < 256)%N) bs ->
    exists z, SimpleCPP.pure_encodes (σ:=σ) (Tnum sz sgn)
                (VALUES_DEFS_IMPL.Vint z) (SimpleCPP.Rval <$> bs).
  Proof.
    intros Hlen Hbs.
    exists (_Z_from_bytes (genv_byte_order σ) sgn bs).
    rewrite /SimpleCPP.pure_encodes /SimpleCPP.encoding_type /= /SimpleCPP.Z_to_bytes.
    split.
    - rewrite /SimpleCPP.in_Z_to_bytes_bounds.
      have Hu := _Z_from_bytes_Unsigned_bound (genv_byte_order σ) bs.
      rewrite Hlen in Hu.
      destruct sgn.
      + rewrite _Z_from_bytes_signed Hlen /to_signed_bits /trim /bitsize.bound /bitsize.min_val /bitsize.max_val /bits_min_val /bits_max_val.
        destruct sz; simpl in *; rewrite Z.mod_small; try lia; case_bool_decide; lia.
      + rewrite /bitsize.bound /bitsize.min_val /bitsize.max_val /bits_min_val /bits_max_val.
        destruct sz; simpl in *; lia.
    - f_equal. symmetry.
      have Hcnt : bitsize.bytesNat (int_rank.bitsize sz) = List.length bs by rewrite Hlen; destruct sz; reflexivity.
      exact: (_Z_to_from_bytes_roundtrip bs sgn (genv_byte_order σ) _ Hbs Hcnt).
  Qed.

  Example simple_char_decodes_all_concrete_bytes ct (bs : list N) :
    List.length bs = N.to_nat (char_type.bytesN ct) ->
    List.Forall (fun b => (b < 256)%N) bs ->
    exists c, SimpleCPP.pure_encodes (σ:=σ) (Tchar_ ct)
                (VALUES_DEFS_IMPL.Vchar c) (SimpleCPP.Rval <$> bs).
  Proof.
    intros Hlen Hbs.
    have Hu := _Z_from_bytes_Unsigned_bound (genv_byte_order σ) bs.
    rewrite Hlen in Hu.
    exists (Z.to_N (_Z_from_bytes (genv_byte_order σ) Unsigned bs)).
    rewrite /SimpleCPP.pure_encodes /SimpleCPP.encoding_type /= /SimpleCPP.Z_to_bytes Z2N.id; last lia.
    split.
    - rewrite /SimpleCPP.in_Z_to_bytes_bounds /bitsize.bound /bitsize.min_val /bitsize.max_val /bits_min_val /bits_max_val.
      destruct ct; simpl in *; lia.
    - f_equal. symmetry.
      have Hcnt : bitsize.bytesNat (char_type.bitsize ct) = List.length bs
        by rewrite Hlen; destruct ct; reflexivity.
      exact: (_Z_to_from_bytes_roundtrip bs Unsigned (genv_byte_order σ) _ Hbs Hcnt).
  Qed.

  Example simple_int_decodes_all_uninit sz sgn :
    SimpleCPP.pure_encodes (σ:=σ) (Tnum sz sgn)
      VALUES_DEFS_IMPL.Vundef (repeat SimpleCPP.Rundef (int_rank.bytesNat sz)).
  Proof.
    rewrite /SimpleCPP.pure_encodes /SimpleCPP.encoding_type /= /SimpleCPP.pure_encodes_undef.
    destruct sz; reflexivity.
  Qed.
End simple_model_validation.
