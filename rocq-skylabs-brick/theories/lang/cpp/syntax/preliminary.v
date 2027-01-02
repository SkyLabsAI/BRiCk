(*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

Require Export elpi.apps.NES.NES.
Require Import stdpp.strings.
Require Export skylabs.prelude.pstring.
Require Import skylabs.lang.cpp.syntax.prelude.
Require Export skylabs.prelude.arith.types.
Require Import skylabs.prelude.lens.
Require Import skylabs.prelude.elpi.derive.lens.

Require Import Flocq.IEEE754.Binary.
Require Import Flocq.IEEE754.Bits.

(* TODO: is this worth its own file? *)

#[local] Set Primitive Projections.
#[local] Notation EqDecision1 T := (∀ (A : Set), EqDecision A -> EqDecision (T A)) (only parsing).
#[local] Notation EqDecision2 T := (∀ (A : Set), EqDecision A -> EqDecision1 (T A)) (only parsing).
#[local] Notation EqDecision3 T := (∀ (A : Set), EqDecision A -> EqDecision2 (T A)) (only parsing).
#[local] Tactic Notation "solve_decision" := intros; solve_decision.


#[local] Open Scope N_scope.

NES.Begin lang_version.
  Variant t : Set :=
  | Cpp98
  | Cpp03
  | Cpp11
  | Cpp14
  | Cpp17
  | Cpp20
  | Cpp23
  | Cpp26.
  #[only(inhabited,eq_dec)] derive t.

  Definition to_N (v : t) : N :=
    match v with
    | Cpp98 => 1998
    | Cpp03 => 2003
    | Cpp11 => 2011
    | Cpp14 => 2014
    | Cpp17 => 2017
    | Cpp20 => 2020
    | Cpp23 => 2023
    | Cpp26 => 2026
    end%N.

  Definition lt (lhs rhs : t) : bool :=
    bool_decide (to_N lhs < to_N rhs)%N.

  Definition le (lhs rhs : t) : bool :=
    bool_decide (to_N lhs <= to_N rhs).

NES.End lang_version.

Definition ident : Set := PrimString.string.
Bind Scope pstring_scope with ident.
#[global] Instance ident_eq: EqDecision ident := _.

(** local names
In a normal C++ program, local names are just identifiers but the internal AST
contains two other types of names corresponding to compiler-generated names.
These are:
- opaque names are used for temporaries, e.g. the location that the result of
  <<e>> is placed in in the following code <<auto [a,b] = e>>.
- the names of indicies of array loops, which the AST uses for primitive array
  copies.

NOTE
Because these other types of names occur so infrequently, we choose [PrimString.string] as
the underlying type and use a special prefix for the inaccessible variable names.
 *)
Module localname.
  Definition t : Set := ident.
  #[global] Bind Scope pstring_scope with localname.t.
  #[global] Instance localname_eq: EqDecision t := _.

  (* these are pseudo constructors for making different types
     of local names. *)

  Definition arrayloop_index (n : N) : t :=
    "!" ++ pstring.N.to_string n.
  Definition opaque (n : N) : t :=
    "%" ++ pstring.N.to_string n.
  Definition anon (n : N) : t :=
    "#" ++ pstring.N.to_string n.
End localname.
#[global] Bind Scope pstring_scope with localname.t.
Notation localname := localname.t.

(** * Type Preliminaries *)

(** ** Type qualifiers
    Morally, these are [bool * bool], but we compress their representation because
    they occur frequently.
    Users should use the projections [q_const] and [q_volatile] and the "constructor"
    [CV] to get something that looks like the product construction.
 *)
Variant type_qualifiers : Set :=
| QCV (* const volatile *)
| QC (* const *)
| QV (* volatile *)
| QM (* no qualifiers *)
.
#[only(inhabited,eq_dec,countable)] derive type_qualifiers.

Definition q_const (q : type_qualifiers) : bool :=
  match q with
  | QCV | QC => true
  | _ => false
  end.
Definition q_volatile (q : type_qualifiers) : bool :=
  match q with
  | QCV | QV => true
  | _ => false
  end.
Definition CV (const volatile : bool) :=
  match const , volatile with
  | true , true => QCV
  | true , false => QC
  | false , true => QV
  | false , false => QM
  end.
Lemma q_const_CV c v : q_const (CV c v) = c.
Proof. destruct c, v; done. Qed.
Lemma q_volatile_CV c v : q_volatile (CV c v) = v.
Proof. destruct c, v; done. Qed.

(* [merge_tq a b] computes the join of the restrictions of [a] and [b],
   i.e. if either [a] or [b] is const/volatile, the result will be const/volatile.
   This is used to compress adjacent qualifiers.
 *)
Definition merge_tq (a b : type_qualifiers) : type_qualifiers :=
  CV (q_const a || q_const b) (q_volatile a || q_volatile b).

#[global] Instance merge_tq_idemp : IdemP (=) merge_tq.
Proof. by intros []. Qed.
#[global] Instance merge_tq_left_id : LeftId (=) QM merge_tq.
Proof. by intros []. Qed.
#[global] Instance merge_tq_right_id : RightId (=) QM merge_tq.
Proof. by intros []. Qed.
#[global] Instance merge_tq_left_absorb : LeftAbsorb (=) QCV merge_tq.
Proof. by intros []. Qed.
#[global] Instance merge_tq_right_absorb : RightAbsorb (=) QCV merge_tq.
Proof. by intros []. Qed.
#[global] Instance merge_tq_comm : Comm (=) merge_tq.
Proof. by intros [] []. Qed.
#[global] Instance merge_tq_assoc : Assoc (=) merge_tq.
Proof. by intros [] [] []. Qed.

Lemma merge_tq_QM_inj q1 q2 : merge_tq q1 q2 = QM -> q1 = QM /\ q2 = QM.
Proof. destruct q1, q2; naive_solver. Qed.

(**
The preorder from
<https://eel.is/c++draft/basic.type.qualifier#5>
*)
Definition tq_le (a b : type_qualifiers) : Prop :=
  ∃ c, b = merge_tq a c.

Definition is_tq_le (a b : type_qualifiers) : bool :=
  bool_decide (a = b) ||
  match a , b with
  | QM , _ => true
  | QC , QCV => true
  | QV , QCV => true
  | _, _ => false
  end.

Lemma tq_le_is_tq_le a b : tq_le a b <-> is_tq_le a b.
Proof.
  split.
  { intros (c & ->). by destruct a, c. }
  { rewrite /is_tq_le=>?. case_bool_decide.
    - subst a. exists QM. by destruct b.
    - destruct a, b; first [ done | by exists QV | by exists QC | by exists QCV ]. }
Qed.

#[global] Instance tq_le_dec : RelDecision tq_le.
Proof.
  refine (fun a b => cast_if (decide (is_tq_le a b))).
  all: abstract (by rewrite tq_le_is_tq_le).
Defined.

(** ** Calling Conventions *)

(* Calling conventions are a little bit beyond what is formally blessed by
   C++, but the are necessary for low level code that links with other
   languages.

   From the C++ standard point of view, we view these as opaque symbols with
   no particular meaning. All that matters is that when you call a function,
   that this calling convention matches between the caller and the callee.
   This is what ensures, for example, that when you call a function implemented
   in another language, that you have the appropriate annotations in place.
   For example, if you were calling an OpenCL kernel, then the function would
   have type [Tfunction (cc:=CC_OpenCLKernel) ..], and you would require that
   annotation in your program.
 *)
Variant calling_conv : Set :=
| CC_C
| CC_MsAbi
| CC_RegCall.
#[only(inhabited,eq_dec,countable)] derive calling_conv.

(* in almost all contexts, we are going to use [CC_C], so we're going to make
   that the default. Clients interested in specifying another calling convention
   should write, e.g., [Tfunction (cc:=CC_RegCall) ..] to specify the
   calling convention explicitly.
 *)
Existing Class calling_conv.
#[global] Existing Instance CC_C.

(** ** Function Arities, i.e. variadic functions or not *)

Variant function_arity : Set :=
| Ar_Definite
| Ar_Variadic.
#[only(inhabited,eq_dec,countable)] derive function_arity.

(* In almost all contexts, we will use [Ar_Definite], so that is the default. *)
Existing Class function_arity.
#[global] Existing Instance Ar_Definite.

(** ** Character types
    See <https://en.cppreference.com/w/cpp/language/types>
 *)
Module char_type.
  Variant t : Set :=
    | Cchar (* signedness defined by platform *)
    | Cwchar (* signedness defined by platform *)
    | C8 (* unsigned *)
    | C16 (* unsigned *)
    | C32. (* unsigned *)
  #[global] Instance t_eq_dec: EqDecision t.
  Proof. solve_decision. Defined.
  #[global] Instance t_countable : Countable t.
  Proof.
    apply (inj_countable'
      (λ cc,
        match cc with
        | Cchar => 0 | Cwchar => 1 | C8 => 2 | C16 => 3 | C32 => 4
        end)
      (λ n,
        match n with
        | 0 => Cchar | 1 => Cwchar | 2 => C8 | 3 => C16 | 4 => C32
        | _ => Cchar	(** dummy *)
        end)).
    abstract (by intros []).
  Defined.

  Definition bytesN (ct : t) : N :=
    match ct with
    | Cchar => 1
    | Cwchar => 4 (* TODO: actually 16-bits on Windows *)
    | C8 => 1
    | C16 => 2
    | C32 => 4
    end.
  #[global] Arguments bytesN !_ /.

  Definition bitsize (ct : t) : bitsize :=
    match ct with
    | Cchar | C8 => bitsize.W8
    | C16 => bitsize.W16
    | Cwchar | C32 => bitsize.W32
    end.

  Lemma bitsize_bytesN (ct : t) :
    bitsize.bytesN (bitsize ct) = bytesN ct.
  Proof. by destruct ct. Qed.

  Definition bitsN (ct : t) : N :=
    8 * bytesN ct.
  #[global] Arguments bitsN !_ /.

  #[global] Notation bitsZ t := (Z.of_N (bitsN t)).

End char_type.
Notation char_type := char_type.t.

(** ** Integer types
    See <https://en.cppreference.com/w/cpp/language/types>
 *)
NES.Begin int_rank.
  (* the rank <https://eel.is/c++draft/conv.rank> *)
  Variant t : Set :=
  | Ichar
  | Ishort
  | Iint
  | Ilong
  | Ilonglong
  | I128.
  #[global] Instance t_inh : Inhabited t.
  Proof. repeat constructor. Qed.
  #[global] Instance t_eq_dec : EqDecision t.
  Proof. solve_decision. Defined.
  Notation rank := t (only parsing).
  #[global] Instance t_countable : Countable t.
  Proof.
    apply (inj_countable'
             (λ cc,
               match cc with
               | Ichar => 1 | Ishort => 2 | Iint => 3 | Ilong => 4 | Ilonglong => 5 | I128 => 6
               end%positive)
             (λ n,
               match n with
               | 1 => Ichar | 2 => Ishort | 3 => Iint | 4 => Ilong | 5 => Ilonglong
               | _ => I128	(** dummy *)
               end%positive)).
    abstract (by intros []).
  Defined.

  (* all of the ranks ordered from smallest to largest *)
  Definition ranks :=
    [Ichar; Ishort; Iint; Ilong; Ilonglong; I128].
NES.End int_rank.
Notation int_rank := int_rank.t.

(** ** The ABI

    This record contains implementation-defined information about a
    translation unit that is chosen by our clang.
    https://eel.is/c++draft/defns.impl.defined#def:behavior,implementation-defined

    The definitions that need [type] are in [abi.v].
 *)
NES.Begin abi.
  (** The size of [long]. All other ranks have the same size on all
      supported targets. *)
  Variant long_bits : Set := Long32 | Long64.
  #[only(inhabited,eq_dec)] derive long_bits.

  Definition long_bitsize (l : long_bits) : bitsize :=
    match l with
    | Long32 => bitsize.W32
    | Long64 => bitsize.W64
    end.

  (** The size of [long] in bytes and in bits. These functions have names so
      that [simpl] and [cbn] keep [long_bitsN l] for a size [l] that is not a
      constructor. A [match] in its place has no name that a hint can find. *)
  Definition long_bytesN (l : long_bits) : N :=
    match l with
    | Long32 => Evaluate (bitsize.bytesN $ long_bitsize Long32)
    | Long64 => Evaluate (bitsize.bytesN $ long_bitsize Long64)
    end.
  Definition long_bitsN (l : long_bits) : N :=
    match l with
    | Long32 => Evaluate (8 * long_bytesN Long32)
    | Long64 => Evaluate (8 * long_bytesN Long64)
    end.

  Record t : Set := mkT
  { long_size : long_bits
    (* ^ the size of [long] *)
  ; uintptr_t_rank : int_rank.t
    (* ^ the size of a pointer *)
  ; size_t_rank : int_rank.t
    (* ^ [size_t] is the unsigned type of this rank *)
  ; ptrdiff_t_rank : int_rank.t
    (* ^ [ptrdiff_t] is the signed type of this rank *)
  ; char_signed : signed
    (* ^ whether or not `char` is signed or unsigned *)
  ; wchar_signed : signed
  ; byte_order : endian
  ; lang_version : lang_version.t
    (* ^ the C++ language version used to compile the translation unit *)
  ; sized_deallocation : bool
    (* ^ whether the usual deallocation functions with a size parameter are
       used (<<-fsized-deallocation>>). This changes the <<operator delete>>
       that a <<delete>> expression or a virtual destructor selects
       (<https://eel.is/c++draft/expr.delete#9>), so the translation units of a
       program must agree on it. *)
  ; aligned_allocation : bool
    (* ^ whether the allocation and deallocation functions with an
       <<std::align_val_t>> parameter are used (<<-faligned-allocation>>). *)
  ; new_alignment : N
    (* ^ <<__STDCPP_DEFAULT_NEW_ALIGNMENT__>> in bytes (<<-fnew-alignment>>):
       a type with a greater alignment is over-aligned
       (<https://eel.is/c++draft/basic.align#3>), and its allocation and
       deallocation use the aligned functions. *)
  ; exceptions : bool
    (* ^ the language option <<CXXExceptions>> of Clang
       (<<-fcxx-exceptions>>, the default; [false] for <<-fno-exceptions>>
       and <<-fno-cxx-exceptions>>). If it is [false], the compiler rejects
       <<throw>> and <<try>>, but not in a system header, and an exception
       that leaves a <<noexcept>> function of the unit does not call
       <<std::terminate>>. No rule of the program logic uses this field. *)
  ; unwind : bool
    (* ^ whether the functions of the translation unit have code for an
       exception that leaves a function call: the cleanup (the destructors,
       and the deallocation function of a new-expression) and the handlers.
       If not, they run none of these. The last argument of [Enew] does not
       depend on this field: with <<-fignore-exceptions>> it can name a
       function that the compiler does not call.

       This field and [exceptions] are both [true] by default and both
       [false] for <<-fno-exceptions>>. They are different for
       <<-fexceptions -fno-cxx-exceptions>>, where only this field is [true],
       and for <<-fignore-exceptions>>, where only [exceptions] is. No rule
       of the program logic uses this field. *)
  ; exn_alignment : N
    (* ^ the alignment in bytes of the storage of an exception object,
       which the runtime of the ABI allocates
       (<https://eel.is/c++draft/except.throw#4>). The type of an exception
       object can have a greater alignment. This value has no meaning for the
       Microsoft ABI: there, the function that throws has the exception
       object in its frame, with the alignment of its type. No rule of the
       program logic uses this field. *)
  }.
  #[only(lens,eq_dec)] derive t.
NES.End abi.
#[global] Arguments abi.long_bitsize !_ /.
#[global] Arguments abi.long_bytesN !_ /.
#[global] Arguments abi.long_bitsN !_ /.

NES.Begin int_rank.
  Definition bitsize (info : abi.t) (ir : t) : bitsize :=
    match ir with
    | Ichar => bitsize.W8
    | Ishort => bitsize.W16
    | Iint => bitsize.W32
    | Ilong => abi.long_bitsize info.(abi.long_size)
    | Ilonglong => bitsize.W64
    | I128 => bitsize.W128
    end.

  (* Having this definition not contain multiplication is helpful *)
  Definition bytesN (info : abi.t) (ir : t) : N :=
    match ir with
    | Ichar => Evaluate (bitsize.bytesN $ bitsize info Ichar)
    | Ishort  => Evaluate (bitsize.bytesN $ bitsize info Ishort)
    | Iint  => Evaluate (bitsize.bytesN $ bitsize info Iint)
    | Ilong  => abi.long_bytesN info.(abi.long_size)
    | Ilonglong  => Evaluate (bitsize.bytesN $ bitsize info Ilonglong)
    | I128  => Evaluate (bitsize.bytesN $ bitsize info I128)
    end.
  Lemma bytesN_ok info (ir : t) :
    bytesN info ir = bitsize.bytesN (bitsize info ir).
  Proof. destruct ir; try done. by rewrite /=; case: (abi.long_size info). Qed.

  Notation bytesNat info t := (N.to_nat (bytesN info t)) (only parsing).
  Lemma bytesNat_ok info (ir : t) :
    bytesNat info ir = bitsize.bytesNat (bitsize info ir).
  Proof. destruct ir; try done. by rewrite /=; case: (abi.long_size info). Qed.

  Definition bitsN (info : abi.t) (ir : t) : N :=
    match ir with
    | Ichar => Evaluate (8 * bytesN info Ichar)
    | Ishort => Evaluate (8 * bytesN info Ishort)
    | Iint => Evaluate (8 * bytesN info Iint)
    | Ilong => abi.long_bitsN info.(abi.long_size)
    | Ilonglong => Evaluate (8 * bytesN info Ilonglong)
    | I128 => Evaluate (8 * bytesN info I128)
    end.

  #[global] Notation bitsZ info t := (Z.of_N (bitsN info t)).

  Definition t_leb (a b : t) : bool :=
    match a , b with
    | Ichar , _ => true
    | Ishort , Ichar => false
    | Ishort , _ => true
    | Iint , (Ichar | Ishort) => false
    | Iint , _ => true
    | Ilong , (Ichar | Ishort | Iint) => false
    | Ilong , _ => true
    | Ilonglong , (Ilonglong | I128) => true
    | Ilonglong , _ => false
    | I128 , I128 => true
    | _ , _ => false
    end.
  Definition t_le (a b : t) : Prop :=
    t_leb a b.

  #[global] Instance t_le_dec : RelDecision t_le :=
    ltac:(rewrite /RelDecision; refine _).

  (* [max] on the rank. *)
  Definition t_max (a b : t) : t :=
    if bool_decide (t_le a b) then b else a.

  Lemma  bitsize_bitsN_of_int_rank info rnk :
    bitsize.bitsN (int_rank.bitsize info rnk) = int_rank.bitsN info rnk.
  Proof. case: rnk => //=. by case: (abi.long_size info). Qed.

  Lemma  bitsize_bitsZ_of_int_rank info rnk :
    bitsize.bitsZ (int_rank.bitsize info rnk) = int_rank.bitsZ info rnk.
  Proof. case: rnk => //=. by case: (abi.long_size info). Qed.

  #[global] Notation max_val info sz := (bitsize.max_val (bitsize info sz)) (only parsing).
  #[global] Notation min_val info sz := (bitsize.min_val (bitsize info sz)) (only parsing).
  #[global] Notation bound info sz  := (bitsize.bound (bitsize info sz))   (only parsing).

NES.End int_rank.
#[deprecated(since="2024-06-22",note="use [int_rank].")]
Notation int_type := int_rank.t (only parsing).
#[global] Arguments int_rank.bytesN _ !_ /.
#[global] Arguments int_rank.bitsN _ !_ /.
(* #[global] Arguments int_rank.bitsize !_ /. TODO: do I want this? *)

Module integral_type.
  Record t : Set := mk { size : int_rank.t ; signedness : signed }.
End integral_type.
(** ** Floating point types
    See <https://en.cppreference.com/w/cpp/language/types>
 *)
Module float_type.
  Variant t : Set :=
    | Ffloat16
    | Ffloat
    | Fdouble
    | Flongdouble
    | Ffloat128.

  #[global] Instance t_eq_dec : EqDecision t := ltac:(solve_decision).
  #[global] Instance t_countable : Countable t.
  Proof.
    apply (inj_countable'
      (λ cc,
        match cc with
        | Ffloat16 => 3 | Ffloat => 0 | Fdouble => 1 | Flongdouble => 2 | Ffloat128 => 4
        end)
      (λ n,
        match n with
        | 0 => Ffloat | 1 => Fdouble | 2 => Flongdouble | 3 => Ffloat16 | 4 => Ffloat128
        | _ => Ffloat	(** dummy *)
        end)).
    abstract (by intros []).
  Defined.

  Definition bytesN (ft : t) : N :=
    match ft with
    | Ffloat16 => 2
    | Ffloat => 4
    | Fdouble => 8
    | Flongdouble => 16
    | Ffloat128 => Evaluate (128 / 8)%N
    end.

  Definition bitsN (ft : t) : N :=
    8 * bytesN ft.

  (** Frontend/checker support predicate. *)
  Definition supported (ft : t) : bool :=
    match ft with
    | Flongdouble => false
    | _ => true
    end.

  (** Object-representation size when it is one of BRiCk's fixed integer
      bit-widths.  For [Flongdouble], this is the 16-byte object size; its
      Flocq bit encoding below has a smaller [bit_width]. *)
  Definition bitsize (ft : t) : bitsize.t :=
    match ft with
    | Ffloat16 => bitsize.W16
    | Ffloat => bitsize.W32
    | Fdouble => bitsize.W64
    | Flongdouble | Ffloat128 => bitsize.W128
    end.

  Lemma bitsize_bytesN (ft : t) :
    bitsize.bytesN (bitsize ft) = bytesN ft.
  Proof. by destruct ft. Qed.

  Lemma bitsize_bitsN (ft : t) :
    bitsize.bitsN (bitsize ft) = bitsN ft.
  Proof. by destruct ft. Qed.

  (** Parameters for [binary_float].

      [mw] is the significand precision, including the implicit leading bit
      for normalized finite values. [ew] is the exponent bound parameter used
      by [binary_float].
   *)
  Definition mw (ft : t) : Z :=
    match ft with
    | Ffloat16 => 11
    | Ffloat => 24
    | Fdouble => 53
    | Flongdouble => 64
    | Ffloat128 => 113
    end.

  Lemma mw_gt_0 (ft : t) : (0 < mw ft)%Z.
  Proof. by destruct ft. Qed.

  Definition ew (ft : t) : Z :=
    match ft with
    | Ffloat16 => 16
    | Ffloat => 128
    | Fdouble => 1024
    | Flongdouble => 16384
    | Ffloat128 => 16384
    end.

  Lemma mw_lt_ew (ft : t) : (mw ft < ew ft)%Z.
  Proof. by destruct ft. Qed.


  (** Parameters for the IEEE bit encoding helpers.

      Flocq's [binary_float] uses the full significand precision [mw],
      including the implicit leading bit for normal finite values, while its
      bit-conversion helpers take the number of stored fraction bits. Thus the
      first bit-conversion parameter is [mw - 1].

      The [binary_float] exponent parameter is [2 ^ (ebits - 1)], so the
      stored exponent width is recovered from [ew].
   *)
  Definition fraction_bits (ft : t) : Z := mw ft - 1.
  Definition exponent_bits (ft : t) : Z := Z.log2 (ew ft) + 1.
  Definition bit_width (ft : t) : Z := 1 + fraction_bits ft + exponent_bits ft.

  Lemma bit_width_nonnegative (ft : t) : (0 <= bit_width ft)%Z.
  Proof. by destruct ft. Qed.

  Lemma bit_width_le_bitsN (ft : t) :
    (bit_width ft <= Z.of_N (bitsN ft))%Z.
  Proof. by destruct ft. Qed.

  Lemma bit_width_bitsize_not_longdouble (ft : t) :
    ft <> Flongdouble -> bit_width ft = bitsize.bitsZ (bitsize ft).
  Proof. by destruct ft. Qed.

  (** The carrier type *)
  Definition car (ft : t) : Set :=
    binary_float (mw ft) (ew ft).

  #[global] Instance full_float_dec : EqDecision full_float.
  Proof. solve_decision. Defined.

  #[global] Instance B2FF_inj' {prec emax} :
    Inj (=) (=) (B2FF prec emax) :=
    B2FF_inj _ _.

  #[global] Instance car_dec {ft : t} : EqDecision (car ft) :=
    inj_eq_dec (B2FF _ _).
End float_type.
Notation float_type := float_type.t.

Module float_value.
  Import float_type.

  (** Build a floating-point value from the usual IEEE sign/exponent/fraction
      bit encoding, interpreted as a non-negative [Z].

      [Flongdouble] is included to keep the function total, but cpp2v should
      only use this helper when Clang's [APFloat] layout matches this implicit
      leading-bit encoding. In particular, x87 long double has an explicit
      integer bit and is not printed through this path. *)
  Definition of_bits (ft : t) : Z -> car ft :=
    match ft with
    | Ffloat16 => binary_float_of_bits (Reduce (fraction_bits Ffloat16)) (Reduce (exponent_bits Ffloat16)) eq_refl eq_refl eq_refl
    | Ffloat => binary_float_of_bits (Reduce (fraction_bits Ffloat)) (Reduce (exponent_bits Ffloat)) eq_refl eq_refl eq_refl
    | Fdouble => binary_float_of_bits (Reduce (fraction_bits Fdouble)) (Reduce (exponent_bits Fdouble)) eq_refl eq_refl eq_refl
    | Flongdouble => binary_float_of_bits (Reduce (fraction_bits Flongdouble)) (Reduce (exponent_bits Flongdouble)) eq_refl eq_refl eq_refl
    | Ffloat128 => binary_float_of_bits (Reduce (fraction_bits Ffloat128)) (Reduce (exponent_bits Ffloat128)) eq_refl eq_refl eq_refl
    end.

  Definition to_bits {ft : t} : car ft -> Z :=
    match ft with
    | Ffloat16 => bits_of_binary_float (Reduce (fraction_bits Ffloat16)) (Reduce (exponent_bits Ffloat16))
    | Ffloat => bits_of_binary_float (Reduce (fraction_bits Ffloat)) (Reduce (exponent_bits Ffloat))
    | Fdouble => bits_of_binary_float (Reduce (fraction_bits Fdouble)) (Reduce (exponent_bits Fdouble))
    | Flongdouble => bits_of_binary_float (Reduce (fraction_bits Flongdouble)) (Reduce (exponent_bits Flongdouble))
    | Ffloat128 => bits_of_binary_float (Reduce (fraction_bits Ffloat128)) (Reduce (exponent_bits Ffloat128))
    end.

  Definition zero (ft : t) : car ft :=
    B754_zero _ _ false.

  Definition signed_zero (ft : t) : bool -> car ft :=
    B754_zero _ _.

  Definition is_zero {ft : t} (v : car ft) : bool :=
    match v with
    | B754_zero _ _ _ => true
    | _ => false
    end.

  Definition is_true {ft : t} (v : car ft) : bool :=
    negb (is_zero v).

  Lemma is_zero_zero (ft : t) : is_zero (zero ft) = true.
  Proof. by destruct ft. Qed.

  Lemma is_true_zero (ft : t) : is_true (zero ft) = false.
  Proof. by destruct ft. Qed.

  Definition is_nan {ft : t} (v : car ft) : bool :=
    Binary.is_nan _ _ v.

  (** A signaling NaN has a clear quiet bit, which is the most significant bit
      of the payload (IEEE 754-2019 6.2.1). MIPS processors without IEEE 754-2008
      NaNs give this bit the opposite meaning. The rules of the logic do not
      depend on it.

      An operation such as [+], [*] or a conversion that gets a signaling NaN
      raises the invalid-operation exception, if the compiled program does this
      operation: compilers can remove it, for example replace [x * 1] by [x].
      Unary minus does not raise it. In the default floating-point environment,
      the exception only sets a status flag. *)
  Definition is_signaling_nan {ft : t} (v : car ft) : bool :=
    match v with
    | B754_nan _ _ _ pl _ => negb (Z.testbit (Zpos pl) (mw ft - 2)%Z)
    | _ => false
    end.

  (** One quiet NaN of the format. It stands for "some NaN" in the functions
      below: the rules of the logic do not say which NaN an operation gives
      ([float_result] in [semantics/values.v]). *)
  Definition default_nan (ft : t) : { nan : car ft | Binary.is_nan _ _ nan = true } :=
    match ft return { nan : car ft | Binary.is_nan _ _ nan = true } with
    | Ffloat16 => exist _ (@B754_nan 11 16 false (Reduce (2 ^ 9)%positive) eq_refl) eq_refl
    | Ffloat => exist _ (@B754_nan 24 128 false (Reduce (2 ^ 22)%positive) eq_refl) eq_refl
    | Fdouble => exist _ (@B754_nan 53 1024 false (Reduce (2 ^ 51)%positive) eq_refl) eq_refl
    | Flongdouble => exist _ (@B754_nan 64 16384 false (Reduce (2 ^ 62)%positive) eq_refl) eq_refl
    | Ffloat128 => exist _ (@B754_nan 113 16384 false (Reduce (2 ^ 111)%positive) eq_refl) eq_refl
    end.

  (** The negation of a NaN: only the sign changes. *)
  Definition opp_nan {ft : t} (v : car ft) : { nan : car ft | Binary.is_nan _ _ nan = true } :=
    match v with
    | B754_nan _ _ s pl Hpl => exist _ (B754_nan _ _ (negb s) pl Hpl) eq_refl
    | _ => default_nan ft
    end.

  (** As [default_nan], this stands for "some NaN". *)
  Definition binop_nan {ft : t} (v1 v2 : car ft) : { nan : car ft | Binary.is_nan _ _ nan = true } :=
    match v1, v2 with
    | B754_nan _ _ s pl Hpl, _ => exist _ (B754_nan _ _ s pl Hpl) eq_refl
    | _, B754_nan _ _ s pl Hpl => exist _ (B754_nan _ _ s pl Hpl) eq_refl
    | _, _ => default_nan ft
    end.

  (** Unary minus changes the sign bit and nothing else, also for a NaN
      (IEEE 754-2019 5.5.1, <<negate>>). But the rules of the logic do not say
      which NaN the program gives ([float_result] in [semantics/values.v]). *)
  Definition opp {ft : t} (v : car ft) : car ft :=
    Bopp _ _ opp_nan v.

  Definition normalize_with_mode (m : BinarySingleNaN.mode) (ft : t) (z e : Z) (signed_zero : bool) : car ft :=
    binary_normalize _ _ (mw_gt_0 ft) (mw_lt_ew ft) m z e signed_zero.

  Definition normalize (ft : t) (z e : Z) (signed_zero : bool) : car ft :=
    normalize_with_mode BinarySingleNaN.mode_NE ft z e signed_zero.

  Definition of_int_with_mode (m : BinarySingleNaN.mode) (ft : t) (z : Z) : car ft :=
    normalize_with_mode m ft z 0 false.

  Definition of_int (ft : t) (z : Z) : car ft :=
    of_int_with_mode BinarySingleNaN.mode_NE ft z.

  Definition to_int {ft : t} (v : car ft) : option Z :=
    match v with
    | B754_zero _ _ _ => Some 0%Z
    | B754_finite _ _ s m e _ =>
        let mag :=
          if (0 <=? e)%Z then Z.shiftl (Zpos m) e else Z.shiftr (Zpos m) (- e)
        in
        Some (if s then (- mag)%Z else mag)
    | _ => None
    end.

  Definition cast_with_mode (m : BinarySingleNaN.mode) (from to : t) (v : car from) : option (car to) :=
    Some
      match v with
      | B754_zero _ _ s => signed_zero to s
      | B754_infinity _ _ s => B754_infinity _ _ s
      | B754_nan _ _ _ _ _ => proj1_sig (default_nan to)
      | B754_finite _ _ s m' e _ =>
          normalize_with_mode m to (if s then (- Zpos m')%Z else Zpos m') e false
      end.

  Definition cast (from to : t) : car from -> option (car to) :=
    cast_with_mode BinarySingleNaN.mode_NE from to.

  Definition add_with_mode (m : BinarySingleNaN.mode) {ft : t} : car ft -> car ft -> car ft :=
    Bplus _ _ (mw_gt_0 ft) (mw_lt_ew ft) binop_nan m.

  Definition sub_with_mode (m : BinarySingleNaN.mode) {ft : t} : car ft -> car ft -> car ft :=
    Bminus _ _ (mw_gt_0 ft) (mw_lt_ew ft) binop_nan m.

  Definition mul_with_mode (m : BinarySingleNaN.mode) {ft : t} : car ft -> car ft -> car ft :=
    Bmult _ _ (mw_gt_0 ft) (mw_lt_ew ft) binop_nan m.

  Definition div_with_mode (m : BinarySingleNaN.mode) {ft : t} : car ft -> car ft -> car ft :=
    Bdiv _ _ (mw_gt_0 ft) (mw_lt_ew ft) binop_nan m.

  (** We fix the rounding mode, we will not support this changing a runtime for the time
      being because that would introduce differences between compile time and runtime evaluation.
   *)
  Definition add {ft : t} : car ft -> car ft -> car ft := add_with_mode BinarySingleNaN.mode_NE.
  Definition sub {ft : t} : car ft -> car ft -> car ft := sub_with_mode BinarySingleNaN.mode_NE.
  Definition mul {ft : t} : car ft -> car ft -> car ft := mul_with_mode BinarySingleNaN.mode_NE.
  Definition div {ft : t} : car ft -> car ft -> car ft := div_with_mode BinarySingleNaN.mode_NE.

  Definition value_compare {ft : t} : car ft -> car ft -> option comparison :=
    Bcompare _ _.

  Lemma value_compare_antisym {ft : t} (x y : car ft) :
    value_compare y x = CompOpp <$> value_compare x y.
  Proof. apply Bcompare_swap. Qed.

  Definition eqb {ft : t} (v1 v2 : car ft) : bool :=
    bool_decide (value_compare v1 v2 = Some Eq).

  Definition neqb {ft : t} (v1 v2 : car ft) : bool :=
    negb (eqb v1 v2).

  Definition ltb {ft : t} (v1 v2 : car ft) : bool :=
    bool_decide (value_compare v1 v2 = Some Lt).

  Definition leb {ft : t} (v1 v2 : car ft) : bool :=
    let cmp := value_compare v1 v2 in
    bool_decide (cmp = Some Lt \/ cmp = Some Eq).

  Definition gtb {ft : t} (v1 v2 : car ft) : bool :=
    ltb v2 v1.

  Definition geb {ft : t} (v1 v2 : car ft) : bool :=
    leb v2 v1.

  Lemma of_to_bits {ft : t} (f : car ft) : of_bits ft (to_bits f) = f.
  Proof.
    destruct ft; simpl in *.
    - exact (binary_float_of_bits_of_binary_float 10 5 (refl_equal _) (refl_equal _) (refl_equal _) f).
    - exact (binary_float_of_bits_of_binary_float 23 8 (refl_equal _) (refl_equal _) (refl_equal _) f).
    - exact (binary_float_of_bits_of_binary_float 52 11 (refl_equal _) (refl_equal _) (refl_equal _) f).
    - exact (binary_float_of_bits_of_binary_float 63 15 (refl_equal _) (refl_equal _) (refl_equal _) f).
    - exact (binary_float_of_bits_of_binary_float 112 15 (refl_equal _) (refl_equal _) (refl_equal _) f).
  Qed.

  #[global] Instance of_to_bits_cancel ft : Cancel (=) (of_bits ft) (@to_bits ft) :=
    @of_to_bits ft.

  Lemma to_bits_range {ft : t} (f : car ft) :
    (0 <= to_bits f < 2 ^ float_type.bit_width ft)%Z.
  Proof.
    destruct ft; simpl in *; apply bits_of_binary_float_range; lia.
  Qed.

  Lemma to_of_bits ft z :
    (0 <= z < 2 ^ float_type.bit_width ft)%Z ->
    to_bits (of_bits ft z) = z.
  Proof.
    destruct ft; simpl; intros Hz; exact: bits_of_binary_float_of_bits.
  Qed.

  Lemma to_of_bits_Ffloat16 z :
    (0 <= z < 2 ^ 16)%Z -> to_bits (of_bits Ffloat16 z) = z.
  Proof. intros Hz. apply to_of_bits. exact Hz. Qed.

  Lemma to_of_bits_Ffloat z :
    (0 <= z < 2 ^ 32)%Z -> to_bits (of_bits Ffloat z) = z.
  Proof. intros Hz. apply to_of_bits. exact Hz. Qed.

  Lemma to_of_bits_Fdouble z :
    (0 <= z < 2 ^ 64)%Z -> to_bits (of_bits Fdouble z) = z.
  Proof. intros Hz. apply to_of_bits. exact Hz. Qed.

  Lemma to_of_bits_Ffloat128 z :
    (0 <= z < 2 ^ 128)%Z -> to_bits (of_bits Ffloat128 z) = z.
  Proof. intros Hz. apply to_of_bits. exact Hz. Qed.

  #[global] Instance to_bits_inj ft : Inj (=) (=) (@to_bits ft) := cancel_inj.

  Lemma value_compare_zero_zero {ft : t} (x y : car ft) :
    is_zero x = true -> is_zero y = true -> value_compare x y = Some Eq.
  Proof.
    destruct ft; destruct x; destruct y; cbn; congruence.
  Qed.

  Lemma value_compare_eq_or_zeros {ft : t} (x y : car ft) :
    value_compare x y = Some Eq -> x = y ∨ is_zero x = true ∧ is_zero y = true.
  Proof.
    destruct ft; destruct x as [sx|sx|sx px Hpx|sx mx ex Hx];
      destruct y as [sy|sy|sy py Hpy|sy my ey Hy]; cbn in *; try congruence.
    all: try (right; done).
    all: try (by destruct sx, sy; cbn in *; simplify_eq; left).
    all: destruct sx, sy; cbn in *; try congruence;
      repeat case_match; simplify_eq; try congruence;
      try match goal with
      | mx : positive, my : positive |- _ =>
          destruct (Pos.compare_cont Eq mx my) eqn:?; cbn in *; simplify_eq; try congruence
      end;
      repeat match goal with
      | H : Some (CompOpp (Pos.compare_cont Eq ?x ?y)) = Some Eq |- _ =>
          let Hxy := fresh in
          assert (Hxy : Pos.compare_cont Eq x y = Eq) by
            (destruct (Pos.compare_cont Eq x y); cbn in H; congruence);
          clear H
      | H : CompOpp (Pos.compare_cont Eq ?x ?y) = Eq |- _ =>
          let Hxy := fresh in
          assert (Hxy : Pos.compare_cont Eq x y = Eq) by
            (destruct (Pos.compare_cont Eq x y); cbn in H; congruence);
          clear H
      | H : Some (CompOpp (Pcompare ?x ?y Eq)) = Some Eq |- _ =>
          let Hxy := fresh in
          assert (Hxy : Pcompare x y Eq = Eq) by
            (destruct (Pcompare x y Eq); cbn in H; congruence);
          clear H
      | H : CompOpp (Pcompare ?x ?y Eq) = Eq |- _ =>
          let Hxy := fresh in
          assert (Hxy : Pcompare x y Eq = Eq) by
            (destruct (Pcompare x y Eq); cbn in H; congruence);
          clear H
      | H : Some (CompOpp ?c) = Some Eq |- _ => destruct c eqn:?; simplify_eq
      | H : CompOpp ?c = Eq |- _ => destruct c eqn:?; simplify_eq
      end;
      repeat match goal with
      | H : Z.compare _ _ = Eq |- _ => apply Z.compare_eq in H; subst
      | H : Eq = Z.compare _ _ |- _ => symmetry in H; apply Z.compare_eq in H; subst
      | H : Pos.compare_cont Eq _ _ = Eq |- _ => apply Pcompare_Eq_eq in H; subst
      | H : Pcompare _ _ Eq = Eq |- _ => apply Pos.compare_eq in H; subst
      | H : Eq = Pcompare _ _ Eq |- _ => symmetry in H; apply Pos.compare_eq in H; subst
      end;
      left; f_equal; apply: proof_irrel.
  Qed.

  Lemma value_compare_eq_nonzero {ft : t} (x y : car ft) :
    value_compare x y = Some Eq ->
    is_zero x = false -> is_zero y = false -> x = y.
  Proof.
    move=> /value_compare_eq_or_zeros [//|[Hx _]] Hnz _.
    by rewrite Hx in Hnz.
  Qed.

  Lemma value_compare_eq_B2R {ft : t} (x y : car ft) :
    value_compare x y = Some Eq -> B2R _ _ x = B2R _ _ y.
  Proof.
    move=> /value_compare_eq_or_zeros [->|[Hx Hy]]; [done|].
    destruct ft; destruct x; destruct y; cbn in *; congruence.
  Qed.

  Lemma value_compare_eq_sym {ft : t} (x y : car ft) :
    value_compare x y = Some Eq -> value_compare y x = Some Eq.
  Proof. by move=> H; rewrite value_compare_antisym H. Qed.

  Lemma value_compare_eq_trans {ft : t} (x y z : car ft) :
    value_compare x y = Some Eq ->
    value_compare y z = Some Eq ->
    value_compare x z = Some Eq.
  Proof.
    intros Hxy Hyz.
    destruct (value_compare_eq_or_zeros _ _ Hxy) as [->|[Hx Hy]]; [done|].
    destruct (value_compare_eq_or_zeros _ _ Hyz) as [<-|[_ Hz]]; [done|].
    by apply value_compare_zero_zero.
  Qed.

  Lemma is_nan_normalize_with_mode m ft z e s :
    is_nan (normalize_with_mode m ft z e s) = false.
  Proof.
    rewrite /is_nan /normalize_with_mode /binary_normalize is_nan_BSN2B'. done.
  Qed.

  (** An integer does not convert to a NaN. *)
  Lemma is_nan_of_int ft z : is_nan (of_int ft z) = false.
  Proof. apply is_nan_normalize_with_mode. Qed.

  Lemma is_nan_opp {ft : t} (v : car ft) : is_nan (opp v) = is_nan v.
  Proof. by destruct v. Qed.

  (** Only a NaN converts to a NaN. *)
  Lemma is_nan_cast from to (v : car from) v' :
    cast from to v = Some v' -> is_nan v' = is_nan v.
  Proof.
    intros [= <-]. destruct v; rewrite ?is_nan_normalize_with_mode //.
    by destruct to.
  Qed.

  (** Each operation gives a NaN if an operand is a NaN. *)
  Lemma is_nan_add {ft : t} (v1 v2 : car ft) :
    is_nan v1 || is_nan v2 = true -> is_nan (add v1 v2) = true.
  Proof. by destruct v1, v2. Qed.
  Lemma is_nan_sub {ft : t} (v1 v2 : car ft) :
    is_nan v1 || is_nan v2 = true -> is_nan (sub v1 v2) = true.
  Proof. by destruct v1, v2. Qed.
  Lemma is_nan_mul {ft : t} (v1 v2 : car ft) :
    is_nan v1 || is_nan v2 = true -> is_nan (mul v1 v2) = true.
  Proof. by destruct v1, v2. Qed.
  Lemma is_nan_div {ft : t} (v1 v2 : car ft) :
    is_nan v1 || is_nan v2 = true -> is_nan (div v1 v2) = true.
  Proof. by destruct v1, v2. Qed.

  (** A NaN is unordered, so a comparison does not depend on its bits. *)
  Lemma value_compare_nan {ft : t} (v1 v2 : car ft) :
    is_nan v1 || is_nan v2 = true -> value_compare v1 v2 = None.
  Proof. by destruct v1, v2. Qed.

  Lemma is_nan_signaling {ft : t} (v : car ft) :
    is_signaling_nan v = true -> is_nan v = true.
  Proof. by destruct v. Qed.
End float_value.

(** * Expression Preliminaries *)

(** Overloadable operators
    TODO: merge the different operator setups!
 *)
Variant OverloadableOperator : Set :=
  (* Unary operators *)
  | OOTilde | OOExclaim
  | OOPlusPlus | OOMinusMinus
  (* Unary & Binary operators *)
  | OOStar | OOPlus | OOMinus
  (* Binary operators *)
  | OOSlash | OOPercent
  | OOCaret | OOAmp | OOPipe | OOEqual (* = *)
  | OOLessLess | OOGreaterGreater
  | OOPlusEqual | OOMinusEqual | OOStarEqual
  | OOSlashEqual | OOPercentEqual | OOCaretEqual | OOAmpEqual
  | OOPipeEqual  | OOLessLessEqual | OOGreaterGreaterEqual
  | OOEqualEqual | OOExclaimEqual
  | OOLess | OOGreater
  | OOLessEqual | OOGreaterEqual | OOSpaceship
  | OOComma
  | OOArrowStar | OOArrow
  | OOSubscript
  (* short-circuiting *)
  | OOAmpAmp | OOPipePipe
  (* n-ary *)
  | OONew (array : bool) | OODelete (array : bool) | OOCall
  | OOCoawait (* | Conditional *)
.
#[global] Instance: EqDecision OverloadableOperator := ltac:(solve_decision).

Variant UnOp : Set :=
| Uminus	(* - *)
| Uplus	(* + *)
| Unot	(* ! *)
| Ubnot	(* ~ *)
| Uunsupported (_ : PrimString.string).
#[global] Instance: EqDecision UnOp.
Proof. solve_decision. Defined.
#[global] Instance UnOp_countable : Countable UnOp.
Proof.
  apply (inj_countable' (fun op =>
    match op with
    | Uminus => GenNode 0 []
    | Uplus => GenNode 1 []
    | Unot => GenNode 2 []
    | Ubnot => GenNode 3 []
    | Uunsupported op => GenNode 4 [GenLeaf op]
    end) (fun t =>
    match t with
    | GenNode 0 [] => Uminus
    | GenNode 1 [] => Uplus
    | GenNode 2 [] => Unot
    | GenNode 3 [] => Ubnot
    | GenNode 4 [GenLeaf op] => Uunsupported op
    | _ => Uminus	(* dummy *)
    end)).
  abstract (by intros []).
Defined.

Variant BinOp : Set :=
| Badd	(* + *)
| Band	(* & *)
| Bcmp	(* <=> *)
| Bdiv	(* / *)
| Beq	(* == *)
| Bge	(* >= *)
| Bgt	(* > *)
| Ble	(* <= *)
| Blt	(* < *)
| Bmul	(* * *)
| Bneq	(* != *)
| Bor	(* | *)
| Bmod	(* % *)
| Bshl	(* << *)
| Bshr	(* >> *)
| Bsub	(* - *)
| Bxor	(* ^ *)
| Bdotp	(* .* *)
| Bdotip	(* ->* *)
| Bunsupported (_ : PrimString.string).
#[global] Instance: EqDecision BinOp.
Proof. solve_decision. Defined.
#[global] Instance BinOp_countable : Countable BinOp.
Proof.
  apply (inj_countable' (fun op =>
    match op with
    | Badd => GenNode 0 []
    | Band => GenNode 1 []
    | Bcmp => GenNode 2 []
    | Bdiv => GenNode 3 []
    | Beq => GenNode 4 []
    | Bge => GenNode 5 []
    | Bgt => GenNode 6 []
    | Ble => GenNode 7 []
    | Blt => GenNode 8 []
    | Bmul => GenNode 9 []
    | Bneq => GenNode 10 []
    | Bor => GenNode 11 []
    | Bmod => GenNode 12 []
    | Bshl => GenNode 13 []
    | Bshr => GenNode 14 []
    | Bsub => GenNode 15 []
    | Bxor => GenNode 16 []
    | Bdotp => GenNode 17 []
    | Bdotip => GenNode 18 []
    | Bunsupported op => GenNode 19 [GenLeaf op]
    end) (fun t =>
    match t with
    | GenNode 0 [] => Badd
    | GenNode 1 [] => Band
    | GenNode 2 [] => Bcmp
    | GenNode 3 [] => Bdiv
    | GenNode 4 [] => Beq
    | GenNode 5 [] => Bge
    | GenNode 6 [] => Bgt
    | GenNode 7 [] => Ble
    | GenNode 8 [] => Blt
    | GenNode 9 [] => Bmul
    | GenNode 10 [] => Bneq
    | GenNode 11 [] => Bor
    | GenNode 12 [] => Bmod
    | GenNode 13 [] => Bshl
    | GenNode 14 [] => Bshr
    | GenNode 15 [] => Bsub
    | GenNode 16 [] => Bxor
    | GenNode 17 [] => Bdotp
    | GenNode 18 [] => Bdotip
    | GenNode 19 [GenLeaf op] => Bunsupported op
    | _ => Badd	(* dummy *)
    end)).
  abstract (by intros []).
Defined.

Definition to_operator (op : BinOp) : option OverloadableOperator :=
  match op with
  | Badd => Some OOPlus
  | Band => Some OOAmp
  | Bcmp => Some OOSpaceship
  | Bdiv => Some OOSlash
  | Beq => Some OOEqualEqual
  | Bge => Some OOGreaterEqual
  | Bgt => Some OOGreater
  | Ble => Some OOLessEqual
  | Blt => Some OOLess
  | Bmul => Some OOStar
  | Bneq => Some OOExclaimEqual
  | Bor => Some OOPipe
  | Bmod => Some OOPercent
  | Bshl => Some OOLessLess
  | Bshr => Some OOGreaterGreater
  | Bsub => Some OOMinus
  | Bxor => Some OOCaret
  | Bdotip => Some OOArrowStar
  | Bdotp | Bunsupported _ => None
  end.

Definition to_operator_equal (op : BinOp) : option OverloadableOperator :=
  match op with
  | Badd => Some OOPlusEqual
  | Band => Some OOAmpEqual
  | Bdiv => Some OOSlashEqual
  | Bmul => Some OOStarEqual
  | Bor => Some OOPipeEqual
  | Bmod => Some OOPercentEqual
  | Bshl => Some OOLessLessEqual
  | Bshr => Some OOGreaterGreaterEqual
  | Bsub => Some OOMinusEqual
  | Bxor => Some OOCaretEqual
  | Bcmp | Beq | Bge | Bgt | Ble | Blt | Bneq
  | Bdotp | Bdotip | Bunsupported _ => None
  end.


(** ** Atomic Builtins *)
Module AtomicOp.
  Definition t : Set := PrimString.string.
  Definition compare : t -> t -> _ := PrimString.compare.
  #[global] Instance t_eqdec: EqDecision t :=
    eqdec_pstring.
End AtomicOp.
#[global] Notation AtomicOp := AtomicOp.t.
#[global] Bind Scope pstring_scope with AtomicOp.t.

(** ** Builtins *)
Module BuiltinFn.
  Definition t : Set := PrimString.string.
  Definition compare : t -> t -> _ := PrimString.compare.
  #[global] Instance t_eqdec: EqDecision t :=
    eqdec_pstring.
End BuiltinFn.
#[global] Notation BuiltinFn := BuiltinFn.t.
#[global] Bind Scope pstring_scope with BuiltinFn.t.

(** ** Dispatch type, i.e. <<virtual>> or <<static>> *)
Variant dispatch_type : Set := Virtual | Direct | Static.
#[global] Instance: EqDecision dispatch_type.
Proof. solve_decision. Defined.
#[deprecated(since="20230716",note="use [dispatch_type].")]
Notation call_type := dispatch_type (only parsing).

(** ** Value categories
    Base value categories as of C++11.
 *)
Variant ValCat : Set := Lvalue | Prvalue | Xvalue.
#[global] Instance: EqDecision ValCat.
Proof. solve_decision. Defined.
#[global] Instance ValCat_countable : Countable ValCat.
Proof.
  apply (inj_countable
    (fun vc => match vc with Lvalue => 1 | Prvalue => 2 | Xvalue => 3 end)
    (fun n =>
    match n with
    | 1 => Some Lvalue
    | 2 => Some Prvalue
    | 3 => Some Xvalue
    | _ => None
    end)
  )%positive.
  abstract (by intros []).
Defined.

(** ** The owner of a lifetime-extended temporary

    What keeps a temporary alive after its full-expression, when it is bound to
    a reference (<https://eel.is/c++draft/class.temporary#6>) or, since C++23,
    when it is in the initializer of a range-based <<for>>
    (<https://eel.is/c++draft/class.temporary#7>). See [Eextended_temp] in
    [core.v].

    - [Automatic], [Static], [Thread]: the variable whose initializer contains
      the temporary, by the storage duration of that variable. The variable can
      be the reference itself, an object with the reference as a subobject, or
      the hidden variable of a structured binding or of a range-based <<for>>.
    - [Member]: the temporary comes from a default member initializer, and Clang
      does not record the variable that this use of it initializes, if there is
      one: it records the data member, or the variable of another use. This is
      also the owner if the use is in the initializer of a variable that does
      not keep the temporary alive, for example in a function argument. The
      storage duration is then not known: it depends on the object that the
      initializer is used for. *)
Module temp_owner.
  Variant t : Set := Automatic | Static | Thread | Member.
  #[global] Instance: EqDecision t := ltac:(solve_decision).
End temp_owner.
#[global] Notation temp_owner := (temp_owner.t).

(** ** The way an operator call is desugared *)
Module operator_impl.
  Import UPoly.

  Variant t {obj_name type : Set} : Set :=
    | Func (fn_name : obj_name) (fn_type : type)
    | MFunc (fn_name : obj_name) (_ : dispatch_type) (fn_type : type).
  #[global] Arguments t : clear implicits.

  #[global] Instance t_eq_dec : EqDecision2 t.
  Proof. solve_decision. Defined.

  Definition functype {name type} (i : t name type) : type :=
    match i with
    | Func _ t => t
    | MFunc _ _ t => t
    end.

  Definition existsb {name type : Set} (f : name -> bool) (g : type -> bool)
    (i : operator_impl.t name type) : bool :=
    match i with
    | Func fn ft
    | MFunc fn _ ft => f fn || g ft
    end.

  Definition fmap {name type name' type' : Set} (f : name -> name') (g : type -> type')
    (i : t name type) : t name' type' :=
    match i with
    | Func fn ft => Func (f fn) (g ft)
    | MFunc fn dt ft => MFunc (f fn) dt (g ft)
    end.
  #[global] Arguments fmap _ _ _ _ _ _ & _ : assert.

  #[universes(polymorphic)]
    Definition traverse@{u | } {F : Set -> Type@{u}} `{!FMap F, !MRet F, AP : !Ap F}
    {name type name' type' : Set} (f : name -> F name') (g : type -> F type')
    (i : t name type) : F (t name' type') :=
    match i with
    | Func fn ft => Func <$> f fn <*> g ft
    | MFunc fn dt ft => (fun fn ft => MFunc fn dt ft) <$> f fn <*> g ft
    end.
  #[global] Arguments traverse _ _ _ _ _ _ _ _ _ & _ _ : assert.
  #[global] Hint Opaque traverse : typeclass_instances.

End operator_impl.

Module new_form.
  Variant t : Set :=
  | Allocating (pass_align : bool)
  | NonAllocating.
  #[global] Instance: EqDecision t := ltac:(solve_decision).
End new_form.
#[global] Notation new_form := (new_form.t).

(** ** The deallocation function of a new-expression

If the initialization of the object of a new-expression exits by an
exception, the new-expression frees the storage with a deallocation
function, if there is a suitable one
(<https://eel.is/c++draft/expr.new#27>). The lookup of this
function is in <https://eel.is/c++draft/expr.new#29> and
<https://eel.is/c++draft/expr.new#30>. [new_cleanup.t] is the function
that Clang selected, and how the new-expression calls it
(<https://eel.is/c++draft/expr.new#32>):

- [fn] is the function and its type.
- The first argument is the pointer that the allocation function returned.
- If [pass_size], the next argument is the size that the allocation
  function got.
- If [pass_align], the next argument is the alignment that the allocation
  function got, or would get.
- The placement arguments of the new-expression come last.

No rule of the program logic uses this function: exceptions have no
semantics.
*)
Module new_cleanup.
  Record t {obj_name type : Set} : Set := mk
  { fn : obj_name * type
  ; pass_size : bool
  ; pass_align : bool }.
  #[global] Arguments t : clear implicits.
  #[global] Arguments mk {_ _} _ _ _ : assert.

  #[global] Instance t_eq_dec : EqDecision2 t.
  Proof. solve_decision. Defined.

  Definition existsb {name type : Set} (f : name -> bool) (g : type -> bool)
      (c : t name type) : bool :=
    f c.(fn).1 || g c.(fn).2.

  Import UPoly.

  #[universes(polymorphic)]
  Definition traverse@{u | } {F : Set -> Type@{u}} `{!FMap F, !MRet F, AP : !Ap F}
      {name type name' type' : Set} (f : name -> F name') (g : type -> F type')
      (c : t name type) : F (t name' type') :=
    (fun n ty => mk (n, ty) c.(pass_size) c.(pass_align)) <$> f c.(fn).1 <*> g c.(fn).2.
  #[global] Arguments traverse _ _ _ _ _ _ _ _ _ _ & _ : assert.
  #[global] Hint Opaque traverse : typeclass_instances.
End new_cleanup.

Definition MethodRef_ (obj_name functype Expr : Set) : Set :=
  (obj_name * dispatch_type * functype) + Expr.

Module MethodRef.
  Definition existsb {name functype Expr : Set}
      (f : name -> bool) (g : functype -> bool) (h : Expr -> bool)
      (a : MethodRef_ name functype Expr) : bool :=
    match a with
    | inl p => f p.1.1 || g p.2
    | inr e => h e
    end.

  Import UPoly.

  Definition fmap {name name' functype functype' Expr Expr' : Set}
    (f : name -> name') (g : functype -> functype')
    (h : Expr -> Expr')
    (m : MethodRef_ name functype Expr) : MethodRef_ name' functype' Expr' :=
    match m with
    | inl p => inl (f p.1.1, p.1.2, g p.2)
    | inr e => inr (h e)
    end.
  #[global] Arguments fmap _ _ _ _ _ _ _ _ _ & _ : assert.

  (* don't use the notation? *)
  #[universes(polymorphic)]
  Definition traverse@{u | } {F : Set -> Type@{u}} `{FM: FMap F, AP : !Ap@{Set u Set Set} F}
  {name name' functype functype' Expr Expr' : Set}
  (f : name -> F name') (g : functype -> F functype')
  (h : Expr -> F Expr')
  (m : MethodRef_ name functype Expr) : F (MethodRef_ name' functype' Expr') :=
    let _ : Ap F := AP in
    match m return F (MethodRef_ name' functype' Expr') with
    | inl p => ap (Ap:=AP) (UPoly.fmap (FMap:=FM) (fun on t => inl (on, p.1.2, t)) $ f p.1.1) $ g p.2
    | inr e => UPoly.fmap (FMap:=FM) inr $ h e
    end.
  #[global] Arguments traverse _ _ _ _ _ _ _ _ _ _ _ & _ _ : assert.
  #[global] Hint Opaque traverse : typeclass_instances.

End MethodRef.

(** ** Exception handlers

A handler of a [Stry] statement: <<catch (exception-declaration) body>>
(<https://eel.is/c++draft/except.pre#nt:handler>).

- [Hcatch x t init body] is <<catch (t x) body>>.
  - [x] is the name of the declared variable. [x] is [None] when the
    exception-declaration has no name, as in <<catch (int)>>.
  - [t] is the declared type, after the adjustment of array and function
    types to pointer types (<https://eel.is/c++draft/except.handle#2>).
    As for all types of the AST, the type of a function does not tell if the
    function is <<noexcept>>, and it does not have the cv- and ref-qualifiers
    of a member function. So [t] and the type of [Ethrow] do not determine
    if a handler for a pointer to a function or to a member function matches:
    <<throw &g>> with <<void g();>> does not match
    <<catch (void ( *p)() noexcept)>>, but the types are equal here.
  - [init] is the initializer of a variable of class type: the call of the
    constructor that Clang selected. Its argument [Eopaque_ref 0 _] is an
    lvalue that designates the exception object, or its base class subobject
    of type [t]. [init] is [None] for a reference and for a type that is not
    a class. In a template, [init] is also [None] for a type-dependent [t].

  The variable is initialized from an lvalue that designates the exception
  object, or its base class subobject
  (<https://eel.is/c++draft/except.handle#15>). Thus a reference is usually
  bound to the exception object. But if a pointer conversion is necessary, it
  is bound to a temporary with the result: <<catch (int* const &p)>> for
  <<throw nullptr>>.
- [Hcatch_all body] is <<catch (...) body>>.

The program logic does not run a handler: see [Stry] in [core.v].
*)
Variant Handler_ {type Expr Stmt : Set} : Set :=
| Hcatch (x : option localname) (t : type) (init : option Expr) (body : Stmt)
| Hcatch_all (body : Stmt).
#[global] Arguments Handler_ : clear implicits.
#[global] Instance Handler__eq_dec : EqDecision3 Handler_.
Proof. solve_decision. Defined.

Module Handler.
  Definition body {type Expr Stmt : Set} (h : Handler_ type Expr Stmt) : Stmt :=
    match h with
    | Hcatch _ _ _ s | Hcatch_all s => s
    end.

  Definition existsb {type Expr Stmt : Set}
      (f : type -> bool) (g : Expr -> bool) (h : Stmt -> bool)
      (a : Handler_ type Expr Stmt) : bool :=
    match a with
    | Hcatch _ t oe s => f t || (if oe is Some e then g e else false) || h s
    | Hcatch_all s => h s
    end.

  Import UPoly.

  #[universes(polymorphic)]
  Definition traverse@{u | } {F : Set -> Type@{u}} `{!FMap F, !MRet F, AP : !Ap F}
      {type type' Expr Expr' Stmt Stmt' : Set}
      (f : type -> F type') (g : Expr -> F Expr') (h : Stmt -> F Stmt')
      (a : Handler_ type Expr Stmt) : F (Handler_ type' Expr' Stmt') :=
    match a with
    | Hcatch x t oe s =>
        Hcatch x <$> f t
          <*> (if oe is Some e then Some <$> g e else mret None)
          <*> h s
    | Hcatch_all s => Hcatch_all <$> h s
    end.
  #[global] Arguments traverse _ _ _ _ _ _ _ _ _ _ _ _ _ & _ : assert.
  #[global] Hint Opaque traverse : typeclass_instances.

End Handler.

Variant SwitchBranch : Set :=
  | Exact (_ : Z)
  | Range (_ _ : Z).
#[global] Instance: EqDecision SwitchBranch.
Proof. solve_decision. Defined.
