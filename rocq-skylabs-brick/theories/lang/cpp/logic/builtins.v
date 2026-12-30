(*
 * Copyright (c) 2020 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.iris.extra.bi.ChargeCompat.
Require Import skylabs.iris.extra.bi.errors.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.prelude.arith.builtins.
Require Import skylabs.lang.cpp.logic.pred.
Require Import skylabs.lang.cpp.logic.path_pred.
Require Import skylabs.lang.cpp.logic.heap_pred.
Require Import skylabs.lang.cpp.logic.wp.

(** ** Endianness *)
(**
TODO: Justify these things being in this file, or move them where they
belong.
*)
Section endian_conversion.
  Context `{Σ : cpp_logic} {σ : genv}.

  Definition to_big_end (sz : bitsize) : Z -> Z :=
    match genv_byte_order σ with
    | Little => bswap sz
    | Big => fun x => x
    end.

  Definition to_little_end (sz : bitsize) : Z -> Z :=
    match genv_byte_order σ with
    | Big => bswap sz
    | Little => fun x => x
    end.

  Definition to_end (endianness: endian) (sz: bitsize) : Z -> Z :=
    match endianness with
    | Big    => to_big_end sz
    | Little => to_little_end sz
    end.

  Definition of_big_end := @to_big_end.
  (** move to builtins.v *)
  Definition of_little_end := @to_little_end.
  (** move to builtins.v *)
  Definition of_end := @to_end.

End endian_conversion.

Section specs.
  Context `{Σ : cpp_logic, σ : genv}.

  Definition ffs_spec sz (n : Z) (Q : val -> epred) : mpred :=
    [| has_type_prop (Vint n) (Tnum sz Signed) |] ** Q (Vint (first_set (int_rank.bitsize (genv_abi σ) sz) n)).

  Definition ctz_spec sz (n : Z) (Q : val -> epred) : mpred :=
    [| has_type_prop (Vint n) (Tnum sz Unsigned) |] ** [| n <> 0 |] ** Q (Vint (trailing_zeros (int_rank.bitsize (genv_abi σ) sz) n)).

  Definition clz_spec sz (n : Z) (Q : val -> epred) : mpred :=
    [| has_type_prop (Vint n) (Tnum sz Unsigned) |] ** [| n <> 0 |] **
    Q (Vint (leading_zeros (int_rank.bitsize (genv_abi σ) sz) n)).
End specs.

Module Type BUILTINS_BASE.

(** ** Wp Semantics for builtins *)
(**
NOTE: we use a non-standard calling convention where values are passed
as if they were all evaluated using [wp_operand].
*)
Parameter wp_builtin : ∀ `{Σ : cpp_logic, σ : genv}
    (b : BuiltinFn) (fty : functype) (** the type of the builtin *)
    (args : list val) (Q : val -> epred), mpred.

Section wp_builtin.
  Context `{Σ : cpp_logic, σ : genv}.
  Implicit Types (Q : val -> epred).

  Axiom wp_builtin_frame : ∀ b fty args Q Q',
    Forall v, Q v -* Q' v
    |-- wp_builtin b fty args Q -* wp_builtin b fty args Q'.

  Axiom wp_builtin_shift : ∀ b fty args Q,
    (|={top}=> wp_builtin b fty args (fun v => |={top}=> Q v))
    |-- wp_builtin b fty args Q.

  #[local] Notation Tfunction ret args :=
    (Tfunction $ FunctionType ret args).

  Axiom wp_expect : forall exp c Q,
      Q exp |-- wp_builtin "__builtin_expect" (Tfunction Tlong (Tlong :: Tlong :: nil)) (exp :: c :: nil) Q.

  Axiom wp_move : forall ret_ty arg_ty arg Q,
    trv_ref QM (drop_reference arg_ty) = ret_ty ->
        Q arg
    |-- wp_builtin "move" (Tfunction ret_ty [arg_ty]) (arg :: nil) Q.

  Axiom wp_forward : forall ret_ty arg_ty arg Q,
    trv_ref QM (drop_reference ret_ty) = arg_ty \/ tref QM (drop_reference ret_ty) = arg_ty ->
        Q arg
    |-- wp_builtin "forward" (Tfunction ret_ty [arg_ty]) (arg :: nil) Q.

  (** Bit computations
   *)

  (* Returns one plus the index of the least significant 1-bit of x,
     or if x is zero, returns zero. *)
  Axiom wp_ffs : forall c Q,
          ffs_spec int_rank.Iint c Q
      |-- wp_builtin "__builtin_ffs" (Tfunction Tint (Tint :: nil)) (Vint c :: nil) Q.

  Axiom wp_ffsl : forall c Q,
          ffs_spec int_rank.Ilong c Q
      |-- wp_builtin "__builtin_ffsl" (Tfunction Tint (Tlong :: nil)) (Vint c :: nil) Q.

  Axiom wp_ffsll : forall c Q,
          ffs_spec int_rank.Ilonglong c Q
      |-- wp_builtin "__builtin_ffsll" (Tfunction Tint (Tlonglong :: nil)) (Vint c :: nil) Q.

  (* Returns the number of trailing 0-bits in x, starting at the least
     significant bit position. If x is 0, the result is undefined. *)

  Axiom wp_ctz : forall c Q,
          ctz_spec int_rank.Iint c Q
      |-- wp_builtin "__builtin_ctz" (Tfunction Tint (Tuint :: nil)) (Vint c :: nil) Q.

  Axiom wp_ctzl : forall c Q,
          ctz_spec int_rank.Ilong c Q
      |-- wp_builtin "__builtin_ctzl" (Tfunction Tint (Tulong :: nil)) (Vint c :: nil) Q.

  Axiom wp_ctzll : forall c Q,
          ctz_spec int_rank.Ilonglong c Q
      |-- wp_builtin "__builtin_ctzll" (Tfunction Tint (Tulonglong :: nil)) (Vint c :: nil) Q.

  (* Returns the number of leading 0-bits in x, starting at the most significant
     bit position. If x is 0, the result is undefined. *)
  Axiom wp_clz : forall c Q,
          clz_spec int_rank.Iint c Q
      |-- wp_builtin "__builtin_clz" (Tfunction Tint (Tuint :: nil)) (Vint c :: nil) Q.

  Axiom wp_clzl : forall c Q,
          clz_spec int_rank.Ilong c Q
      |-- wp_builtin "__builtin_clzl" (Tfunction Tint (Tulong :: nil)) (Vint c :: nil) Q.

  Axiom wp_clzll : forall c Q,
          clz_spec int_rank.Ilonglong c Q
      |-- wp_builtin "__builtin_clzll" (Tfunction Tint (Tulonglong :: nil)) (Vint c :: nil) Q.

  (* Returns x with the order of the bytes reversed; for example, 0xaabb becomes
     0xbbaa. Byte here always means exactly 8 bits. *)
  Axiom wp_bswap16 : forall sz (_ : int_rank.bitsize (genv_abi σ) sz = bitsize.W16) x Q,
          [| has_type_prop (Vint x) $ Tnum sz Unsigned |] ** Q (Vint (bswap bitsize.W16 x))
      |-- wp_builtin "__builtin_bswap16" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
          (Vint x :: nil) Q.

  Axiom wp_bswap32 : forall sz (_ : int_rank.bitsize (genv_abi σ) sz = bitsize.W32) x Q,
          [| has_type_prop (Vint x) $ Tnum sz Unsigned |] ** Q (Vint (bswap bitsize.W32 x))
      |-- wp_builtin "__builtin_bswap32" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
          (Vint x :: nil) Q.

  Axiom wp_bswap64 : forall sz (_ : int_rank.bitsize (genv_abi σ) sz = bitsize.W64) x Q,
          [| has_type_prop (Vint x) (Tnum sz Unsigned) |] ** Q (Vint (bswap bitsize.W64 x))
      |-- wp_builtin "__builtin_bswap64" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
          (Vint x :: nil) Q.

  Axiom wp_bswap128 : forall sz x Q,
      int_rank.bitsize (genv_abi σ) sz = bitsize.W128 ->
          [| has_type_prop (Vint x) (Tnum sz Unsigned) |] ** Q (Vint (bswap bitsize.W128 x))
      |-- wp_builtin "__builtin_bswap128" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
        (Vint x :: nil) Q.

  (** std::launder (http://eel.is/c++draft/ptr.launder) *)
  Axiom wp_launder : forall ty res newp Q,
      provides_storage res newp ty ** (provides_storage res newp ty -* Q (Vptr newp))
      |-- wp_builtin "__builtin_launder" (Tfunction (Tptr Tvoid) (Tptr Tvoid :: nil))
          (Vptr res :: nil) Q.

  (** <<__builtin_addressof(e)>> is the address of the object or function that
      the glvalue <<e>> denotes. It does not call an overloaded <<operator&>>.

      Clang has its own type checking for this builtin function. Thus, cpp2v
      prints each call at the type <<void*(void&)>>. *)
  Axiom wp_addressof : forall ty p Q,
      Q (Vptr p)
      |-- wp_builtin "__builtin_addressof" (Tfunction (Tptr ty) (Tref ty :: nil))
          (Vref p :: nil) Q.

  (** <<__builtin_is_constant_evaluated()>> is <<true>> in a manifestly
      constant-evaluated expression, and in each function that such an
      expression calls. In any other evaluation it is <<false>>.
      https://eel.is/c++draft/meta.const.eval
      https://eel.is/c++draft/expr.const.defns

      A proof must cover both results. A rule that gives <<false>> is unsound:
      <<
      constexpr int f() { return __builtin_is_constant_evaluated() ? 13 : 17; }
      int g() { return f(); }                // 17
      int h() { const int n = f(); return n; } // 13
      >>
      The initializer of <<n>> is constant-evaluated, because <<n>> is usable in
      constant expressions. cpp2v prints it as the call <<f()>>, the same as in
      <<g>>, and the proof of <<f>> is for all callers. *)
  Axiom wp_is_constant_evaluated : forall Q,
      (Forall b : bool, Q (Vbool b))
      |-- wp_builtin "__builtin_is_constant_evaluated" (Tfunction Tbool nil) nil Q.

End wp_builtin.
End BUILTINS_BASE.

Module Type BUILTINS_DERIVED (Import B : BUILTINS_BASE).

#[local] Arguments ERROR {_ _} _%_bs : assert.

Section wp_builtin.
  Context `{Σ : cpp_logic, σ : genv}.
  Implicit Types (Q : val -> epred).

  #[local] Notation PROPER R := (
    ∀ b fty args,
    Proper (pointwise_relation _ R ==> R) (wp_builtin b fty args)
  ) (only parsing).
  #[global] Instance: Params (@wp_builtin) 6 := {}.
  #[global] Instance wp_builtin_mono : PROPER bi_entails.
  Proof.
    intros * Q1 Q2 HQ.
    iApply wp_builtin_frame. iIntros (?).
    by iApply HQ.
  Qed.
  #[global] Instance wp_builtin_flip_mono : PROPER (flip bi_entails).
  Proof. repeat intro. exact: wp_builtin_mono. Qed.
  #[global] Instance wp_builtin_proper : PROPER equiv.
  Proof. intros * Q1 Q2 HQ. by split'; apply: wp_builtin_mono=>?; rewrite HQ. Qed.

  #[local] Notation Tfunction ret args :=
    (Tfunction $ FunctionType ret args).

  Lemma wp_unreachable : forall Q,
      False |-- wp_builtin "__builtin_unreachable" (Tfunction Tvoid nil) nil Q.
  Proof. intros. iIntros "[]". Qed.

  (** [wp_ffsl_abi] is the axiom [wp_ffsl] with the ABI from [GenvAbi]. *)
  Lemma wp_ffsl_abi {info} {HA : GenvAbi σ info} c Q :
          [| has_type_prop (Vint c) Tlong |] **
          Q (Vint (first_set (int_rank.bitsize info int_rank.Ilong) c))
      |-- wp_builtin "__builtin_ffsl" (Tfunction Tint (Tlong :: nil)) (Vint c :: nil) Q.
  Proof. destruct HA as [<-]. exact: wp_ffsl. Qed.

  (** [wp_ctzl_abi] is the axiom [wp_ctzl] with the ABI from [GenvAbi]. *)
  Lemma wp_ctzl_abi {info} {HA : GenvAbi σ info} c Q :
          [| has_type_prop (Vint c) Tulong |] ** [| c <> 0 |] **
          Q (Vint (trailing_zeros (int_rank.bitsize info int_rank.Ilong) c))
      |-- wp_builtin "__builtin_ctzl" (Tfunction Tint (Tulong :: nil)) (Vint c :: nil) Q.
  Proof. destruct HA as [<-]. exact: wp_ctzl. Qed.

  (** [wp_clzl_abi] is the axiom [wp_clzl] with the ABI from [GenvAbi]. *)
  Lemma wp_clzl_abi {info} {HA : GenvAbi σ info} c Q :
          [| has_type_prop (Vint c) Tulong |] ** [| c <> 0 |] **
          Q (Vint (leading_zeros (int_rank.bitsize info int_rank.Ilong) c))
      |-- wp_builtin "__builtin_clzl" (Tfunction Tint (Tulong :: nil)) (Vint c :: nil) Q.
  Proof. destruct HA as [<-]. exact: wp_clzl. Qed.

  (** [wp_bswap16_abi] is the axiom [wp_bswap16] with the ABI from
      [GenvAbiFor]. *)
  Lemma wp_bswap16_abi sz {info} {HA : GenvAbiFor σ sz info}
      (_ : int_rank.bitsize info sz = bitsize.W16) x Q :
          [| has_type_prop (Vint x) $ Tnum sz Unsigned |] ** Q (Vint (bswap bitsize.W16 x))
      |-- wp_builtin "__builtin_bswap16" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
          (Vint x :: nil) Q.
  Proof. destruct HA as [[<-]]. exact: wp_bswap16. Qed.

  (** [wp_bswap32_abi] is the axiom [wp_bswap32] with the ABI from
      [GenvAbiFor]. *)
  Lemma wp_bswap32_abi sz {info} {HA : GenvAbiFor σ sz info}
      (_ : int_rank.bitsize info sz = bitsize.W32) x Q :
          [| has_type_prop (Vint x) $ Tnum sz Unsigned |] ** Q (Vint (bswap bitsize.W32 x))
      |-- wp_builtin "__builtin_bswap32" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
          (Vint x :: nil) Q.
  Proof. destruct HA as [[<-]]. exact: wp_bswap32. Qed.

  (** [wp_bswap64_abi] is the axiom [wp_bswap64] with the ABI from
      [GenvAbiFor]. *)
  Lemma wp_bswap64_abi sz {info} {HA : GenvAbiFor σ sz info}
      (_ : int_rank.bitsize info sz = bitsize.W64) x Q :
          [| has_type_prop (Vint x) (Tnum sz Unsigned) |] ** Q (Vint (bswap bitsize.W64 x))
      |-- wp_builtin "__builtin_bswap64" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
          (Vint x :: nil) Q.
  Proof. destruct HA as [[<-]]. exact: wp_bswap64. Qed.

  (** [wp_bswap128_abi] is the axiom [wp_bswap128] with the ABI from
      [GenvAbiFor]. *)
  Lemma wp_bswap128_abi sz {info} {HA : GenvAbiFor σ sz info} x Q :
      int_rank.bitsize info sz = bitsize.W128 ->
          [| has_type_prop (Vint x) (Tnum sz Unsigned) |] ** Q (Vint (bswap bitsize.W128 x))
      |-- wp_builtin "__builtin_bswap128" (Tfunction (Tnum sz Unsigned) (Tnum sz Unsigned :: nil))
        (Vint x :: nil) Q.
  Proof. destruct HA as [[<-]]. exact: wp_bswap128. Qed.

  Lemma wp_trap : forall Q,
      False |-- wp_builtin "__builtin_trap" (Tfunction Tvoid nil) nil Q.
  Proof. intros. iIntros "[]". Qed.
End wp_builtin.

(** ** Builtin functions *)

Definition read_args `{Σ : cpp_logic, σ : genv} :=
  fix read_args (targs : list decltype) (ls : list ptr) (Q : list val -> epred) : mpred :=
  match targs , ls with
  | nil , nil => Q nil
  | t :: ts , p :: ps =>
    Exists v, (Exists q, p |-> primR (to_heap_type t) q v ** True) //\\
    read_args ts ps (fun vs => Q (v :: vs))
  | _ , _ => ERROR "read_args"
  end.
#[global] Hint Opaque read_args : typeclass_instances sl_opacity.

Section with_Σ.
  Context `{Σ : cpp_logic, σ : genv}.
  Implicit Types (Q : list val -> epred).

  Lemma read_args_frame targs args Q Q' :
    Forall vs, Q vs -* Q' vs
    |-- read_args targs args Q -* read_args targs args Q'.
  Proof.
    move: Q Q' args. induction targs; intros; destruct args; cbn; auto.
    { iIntros "HQ ?". by iApply "HQ". }
    { iIntros "HQ (%v & A)". iExists v.
      iSplit; [by iDestruct "A" as "[$ _]" | iDestruct "A" as "[_ A]"].
      iApply (IHtargs with "[HQ] A"). iIntros (?) "?".
      by iApply "HQ". }
  Qed.

  #[local] Notation PROPER R := (
    ∀ targs args,
    Proper (pointwise_relation _ R ==> R) (read_args targs args)
  ) (only parsing).
  #[global] Instance: Params (@read_args) 5 := {}.
  #[global] Instance read_args_mono : PROPER bi_entails.
  Proof.
    intros * Q1 Q2 HQ.
    iApply read_args_frame. iIntros (?).
    by iApply HQ.
  Qed.
  #[global] Instance read_args_flip_mono : PROPER (flip bi_entails).
  Proof. repeat intro. exact: read_args_mono. Qed.
  #[global] Instance read_args_proper : PROPER equiv.
  Proof. intros * Q1 Q2 HQ. by split'; apply: read_args_mono=>?; rewrite HQ. Qed.
End with_Σ.

(**
[wp_builtin_func b fty args Q] captures the semantics of applying
builtin [b] with type [fty] to arguments [args] in the standard
calling convention.
*)
#[local]
Definition wp_builtin_func' `{Σ : cpp_logic, σ : genv} (u : bool)
    (b : BuiltinFn) (fty : functype) (args : list ptr) (Q : ptr -> epred) : mpred :=
  |={top}=>?u
  match fty with
  | Tfunction (FunctionType rty targs) =>
    let* vs := read_args targs args in
    let* v := wp_builtin b fty vs in
    Forall p : ptr, p |-> primR (to_heap_type rty) 1$m v -* |={top}=>?u Q p
  | _ => ERROR "wp_builtin_func"
  end.
Definition wp_builtin_func `{Σ : cpp_logic, σ : genv} :=
  Cbn (Reduce (wp_builtin_func' true)).
#[global] Hint Opaque wp_builtin_func : typeclass_instances sl_opacity.

Section with_Σ.
  Context `{Σ : cpp_logic, σ : genv}.
  Implicit Types (Q : ptr -> epred).

  Lemma wp_builtin_func_frame b fty args Q Q' :
    Forall p, Q p -* Q' p
    |-- wp_builtin_func b fty args Q -* wp_builtin_func b fty args Q'.
  Proof.
    rewrite /wp_builtin_func. iIntros "HQ >wp !>".
    destruct fty; try by rewrite {1}ERROR_elim.
    iApply (read_args_frame with "[HQ] wp"). iIntros (?).
    iApply wp_builtin_frame.  iIntros "% HR % R".
    iApply "HQ". by iApply "HR".
  Qed.

  #[local] Notation PROPER R := (
    ∀ b fty args,
    Proper (pointwise_relation _ R ==> R) (wp_builtin_func b fty args)
  ) (only parsing).
  #[global] Instance: Params (@wp_builtin_func) 6 := {}.
  #[global] Instance wp_builtin_func_mono : PROPER bi_entails.
  Proof.
    intros * Q1 Q2 HQ.
    iApply wp_builtin_func_frame. iIntros (?).
    by iApply HQ.
  Qed.
  #[global] Instance wp_builtin_func_flip_mono : PROPER (flip bi_entails).
  Proof. repeat intro. exact: wp_builtin_func_mono. Qed.
  #[global] Instance wp_builtin_func_proper : PROPER equiv.
  Proof. intros * Q1 Q2 HQ. by split'; apply: wp_builtin_func_mono=>?; rewrite HQ. Qed.

  Lemma wp_builtin_func_shift b fty args Q :
    (|={top}=> wp_builtin_func b fty args (fun p => |={top}=> Q p))
    |-- wp_builtin_func b fty args Q.
  Proof.
    rewrite /wp_builtin_func. iIntros ">>wp !>".
    destruct fty; try by rewrite {1}ERROR_elim.
    iApply (read_args_frame with "[] wp"). iIntros (?).
    iApply wp_builtin_frame.  iIntros "% HR % R".
    by iMod ("HR" with "R").
  Qed.

  Lemma wp_builtin_func_intro b fty args Q :
    Cbn (Reduce (wp_builtin_func' false b fty args Q))
    |-- wp_builtin_func b fty args Q.
  Proof.
    rewrite /wp_builtin_func. destruct fty; auto. rewrite -fupd_intro.
    iApply read_args_frame. iIntros (?).
    iApply wp_builtin_frame. iIntros "% HQ % ? !>". by iApply "HQ".
  Qed.

  Lemma wp_builtin_func_elim b fty args Q :
    wp_builtin_func b fty args Q
    |-- Cbn (Reduce (wp_builtin_func' true b fty args Q)).
  Proof. done. Qed.
End with_Σ.

End BUILTINS_DERIVED.

Module Type BUILTINS_SIG := BUILTINS_BASE <+ BUILTINS_DERIVED.

(** The instance for BRiCk. [Include] of a module type declares its
    parameters and axioms, and defines the rest. *)
Module Export builtins <: BUILTINS_SIG.
  Include BUILTINS_SIG.
End builtins.
