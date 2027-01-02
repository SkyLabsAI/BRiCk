(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** Export (not global) instances of [Countable] for the syntax of C++. Claude (an
    AI model of Anthropic) wrote this file.

    A value is encoded as a tree: a node has the number of a constructor and
    the trees of the arguments of that constructor. The tactics [enc], [dec]
    and [rt] write the encoder, the decoder and the proof that the decoder
    inverts the encoder. They read the definition of the type, so a new
    constructor of a type below needs no change in this file. A new type in
    an argument needs an instance, or a line in the tables of the containers
    if it has a recursive type as a parameter.

    [syntax.v] does not export this file, and the instances are active only
    where it is imported: the program logic does not need them. There is no
    instance for [localname] and [field_name.t]: they unfold to types that
    have one, and type class search would use a new instance also for
    [PrimString.string].

    The instances are opaque: nothing computes with them. The pointer models
    require this file, so each client loads it; opaque proofs are not loaded
    with it. The proofs [rt_*] of the containers are transparent, because the
    guard condition of the proofs for the recursive types needs them. *)

Require Import stdpp.countable.
Require Import Flocq.IEEE754.Binary.
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.pstring.
Require Import skylabs.lang.cpp.syntax.core.
Require Import skylabs.lang.cpp.syntax.compare.
Require Import skylabs.lang.cpp.syntax.extras.
Require Import skylabs.lang.cpp.syntax.decl.
Require Import skylabs.lang.cpp.syntax.translation_unit.
From Ltac2 Require Import Ltac2.
#[local] Set Default Proof Mode "Classic".

Module codec.

Notation tree := (gen_tree positive).

(** ** Combinators *)

Definition enc_leaf `{Countable A} (x : A) : tree := GenLeaf (encode x).
Definition dec_leaf `{Countable A} (t : tree) : option A :=
  match t with GenLeaf p => decode p | _ => None end.
Lemma rt_leaf `{Countable A} (x : A) : dec_leaf (enc_leaf x) = Some x.
Proof. apply decode_encode. Qed.

(** One argument of a constructor. *)
Definition obind {A B : Type} (o : option A) (f : A -> option B) : option B :=
  match o with Some a => f a | None => None end.
Lemma obind_rt {A B : Type} (o : option A) (a : A) (f : A -> option B) r :
  o = Some a -> f a = r -> obind o f = r.
Proof. by intros -> <-. Qed.

Section list.
  Context {A : Type} (enc : A -> tree) (dec : tree -> option A).
  Definition enc_list (l : list A) : tree :=
    GenNode 0 ((fix go l := match l with nil => nil | x :: l => enc x :: go l end) l).
  Definition dec_list (t : tree) : option (list A) :=
    match t with
    | GenLeaf _ => None
    | GenNode _ ts =>
        (fix go ts := match ts with
                      | nil => Some nil
                      | t :: ts => obind (dec t) (fun x => obind (go ts) (fun l => Some (x :: l)))
                      end) ts
    end.
  Definition rt_list (rt : forall x, dec (enc x) = Some x) : forall l, dec_list (enc_list l) = Some l :=
    fix go l := match l with
                | nil => eq_refl
                | x :: l => obind_rt _ _ _ _ (rt x) (obind_rt _ _ _ _ (go l) eq_refl)
                end.
End list.

(** ** Tactics

    For an argument type [A], [enc_for], [dec_for] and [rt_for] give the
    encoder, the decoder and the proof that they agree: a hypothesis (a
    recursive call, or a section variable), the function of a container, or
    the functions for a leaf, which is a type that is already countable. *)
Module Export tactics.
  Ltac head t := lazymatch t with ?f _ => head f | _ => t end.
  (** One step of the encoder and of the decoder. *)
  Ltac reduce :=
    match goal with
    | |- ?dec (?enc _) = _ => let d := head dec in let e := head enc in cbn [d e]
    | |- _ => idtac (* the functions have no names *)
    end.

  Import Ltac2.Ltac2.

  (** The first hypothesis whose type has the property [f]. *)
  Ltac2 rec first_hyp (f : constr -> bool) (hs : (ident * constr option * constr) list) : constr option :=
    match hs with
    | [] => None
    | h :: hs =>
        let (x, _, ty) := h in
        if f ty then Some (Control.hyp x) else first_hyp f hs
    end.

  Ltac2 arg_type (ty : constr) : constr option :=
    match Constr.Unsafe.kind ty with
    | Constr.Unsafe.Prod b _ => Some (Constr.Binder.type b)
    | _ => None
    end.

  Ltac2 is_enc a ty :=
    Constr.equal ty constr:($a -> tree).
  Ltac2 is_dec a ty :=
    Constr.equal ty constr:(tree -> option $a).
  Ltac2 is_rt a ty :=
    lazy_match! ty with
    | forall x : ?b, _ = Some _ => Constr.equal a b
    | _ => false
    end.

  Ltac2 rec find (hyp : constr -> constr -> bool)
      (leaf : constr -> constr) (cont : (constr -> constr) -> constr -> constr option)
      (a : constr) : constr :=
    match first_hyp (hyp a) (Control.hyps ()) with
    | Some f => f
    | None =>
        match cont (find hyp leaf cont) a with
        | Some f => f
        | None => leaf a
        end
    end.

  Ltac2 rec positive_of_int (n : int) : constr :=
    if Int.equal n 1 then constr:(xH)
    else
      let m := positive_of_int (Int.div n 2) in
      if Int.equal (Int.mod n 2) 0 then constr:(xO $m) else constr:(xI $m).

  (** The encoder: one goal for each constructor, with its arguments. *)
  Ltac2 encoder (for_ : constr -> constr) :=
    let n := { contents := 1 } in
    let x := Fresh.in_goal @x in
    intro $x;
    let v := Control.hyp x in
    ltac1:(v |- case v) (Ltac1.of_constr v);
    Control.enter (fun () =>
      let k := n.(contents) in
      n.(contents) := Int.add k 1;
      let rec args acc :=
        lazy_match! goal with
        | [ |- forall _ : ?a, _ ] =>
            let y := Fresh.in_goal @y in
            intro $y;
            let e := for_ a in
            let y := Control.hyp y in
            args (constr:($e $y) :: acc)
        | [ |- _ ] => acc
        end in
      let acc := args [] in
      let ts := List.fold_left (fun ts t => constr:(@cons tree $t $ts)) constr:(@nil tree) acc in
      let k := positive_of_int k in
      exact (GenNode 0 (GenLeaf $k :: $ts))).

  (** The last hypothesis of the type [a]. *)
  Ltac2 last_hyp (a : constr) : ident :=
    let (x, _, _) := List.find (fun h => let (_, _, ty) := h in Constr.equal ty a)
      (List.rev (Control.hyps ())) in x.

  (** The decoder: it finds the constructor by its number. The arguments of a
      node that has the wrong number of them do not matter. *)
  Ltac2 rec decode_args (for_ : constr -> constr) (f : constr) (ts : ident) :=
    let ty := Constr.type f in
    match arg_type ty with
    | None => exact (Some $f)
    | Some a =>
        let d := for_ a in
        let v := Control.hyp ts in
        refine '(match $v with nil => None | cons t ts => _ end);
        Control.enter (fun () =>
          let ts' := last_hyp constr:(list tree) in
          let t := Control.hyp (last_hyp constr:(tree)) in
          let x := Fresh.in_goal @x in
          refine '(obind ($d $t) _);
          intro $x;
          let x := Control.hyp x in
          decode_args for_ constr:($f $x) ts')
    end.

  Ltac2 decoder (for_ : constr -> constr) :=
    let ty := lazy_match! goal with [ |- tree -> option ?ty ] => ty end in
    let ty := Std.eval_hnf ty in
    let (h, params) := match Constr.Unsafe.kind ty with
      | Constr.Unsafe.App h l => (h, l)
      | _ => (ty, Array.empty)
      end in
    let (ind, inst) := match Constr.Unsafe.kind h with
      | Constr.Unsafe.Ind ind inst => (ind, inst)
      | _ => Control.throw (Tactic_failure (Some (Message.of_constr ty)))
      end in
    let data := Ind.data ind in
    let n := Ind.nconstructors data in
    refine '(fun t => match t with GenNode _ (cons (GenLeaf k) ts) => _ | _ => None end);
    let ts := last_hyp constr:(list tree) in
    (* The number of the constructor is [i + step * k]. *)
    let rec go i step (k : ident) :=
      if Int.gt (Int.add i step) n then exact None
      else
        let c := Constr.Unsafe.make
          (Constr.Unsafe.Constructor (Ind.get_constructor data (Int.sub (Int.add i step) 1)) inst) in
        let c := Constr.Unsafe.make (Constr.Unsafe.App c params) in
        let v := Control.hyp k in
        let twice := Int.mul 2 step in
        refine '(match $v with xI k => _ | xO k => _ | xH => _ end) >
          [ go (Int.add i step) twice (last_hyp constr:(positive))
          | go i twice (last_hyp constr:(positive))
          | decode_args for_ c ts ] in
    go 0 1 (last_hyp constr:(positive)).

  (** The proof that they agree. *)
  Ltac2 rec agree_args (for_ : constr -> constr) (xs : (constr * constr) list) :=
    match xs with
    | [] => reflexivity
    | xa :: xs =>
        let (x, a) := xa in
        let r := for_ a in
        refine '(obind_rt _ _ _ _ ($r $x) _);
        agree_args for_ xs
    end.
  Ltac2 agree (for_ : constr -> constr) :=
    let x := Fresh.in_goal @x in
    intro $x;
    let v := Control.hyp x in
    ltac1:(v |- case v) (Ltac1.of_constr v);
    Control.enter (fun () =>
      let rec args acc :=
        lazy_match! goal with
        | [ |- forall _ : ?a, _ ] =>
            let y := Fresh.in_goal @y in
            intro $y;
            let y := Control.hyp y in
            args ((y, a) :: acc)
        | [ |- _ ] => List.rev acc
        end in
      let xs := args [] in
      ltac1:(reduce);
      agree_args for_ xs).

  Ltac2 mutable enc_container (_ : constr -> constr) (_ : constr) : constr option := None.
  Ltac2 mutable dec_container (_ : constr -> constr) (_ : constr) : constr option := None.
  Ltac2 mutable rt_container (_ : constr -> constr) (_ : constr) : constr option := None.
  Ltac2 enc_for a := find is_enc (fun a => constr:(enc_leaf (A:=$a))) enc_container a.
  Ltac2 dec_for a := find is_dec (fun a => constr:(dec_leaf (A:=$a))) dec_container a.
  Ltac2 rt_for a := find is_rt (fun a => constr:(rt_leaf (A:=$a))) rt_container a.
  Ltac2 enc () := encoder enc_for.
  Ltac2 dec () := decoder dec_for.
  Ltac2 rt () := agree rt_for.
End tactics.
Ltac enc := ltac2:(enc ()).
Ltac dec := ltac2:(dec ()).
Ltac rt := ltac2:(rt ()).

Section containers.
  Context {A B : Type}.
  Context (enc1 : A -> tree) (dec1 : tree -> option A) (rt1 : forall x, dec1 (enc1 x) = Some x).
  Context (enc2 : B -> tree) (dec2 : tree -> option B) (rt2 : forall x, dec2 (enc2 x) = Some x).

  Definition enc_prod : A * B -> tree := ltac:(enc).
  Definition dec_prod : tree -> option (A * B) := ltac:(dec).
  Definition rt_prod : forall x, dec_prod (enc_prod x) = Some x := ltac:(rt).

  Definition enc_sum : A + B -> tree := ltac:(enc).
  Definition dec_sum : tree -> option (A + B) := ltac:(dec).
  Definition rt_sum : forall x, dec_sum (enc_sum x) = Some x := ltac:(rt).

  Definition enc_option : option A -> tree := ltac:(enc).
  Definition dec_option : tree -> option (option A) := ltac:(dec).
  Definition rt_option : forall x, dec_option (enc_option x) = Some x := ltac:(rt).
End containers.

Ltac2 Set enc_container := fun f a =>
  match! a with
  | list ?a => let a := f a in Some constr:(enc_list $a)
  | option ?a => let a := f a in Some constr:(enc_option $a)
  | prod ?a ?b => let a := f a in let b := f b in Some constr:(enc_prod $a $b)
  | sum ?a ?b => let a := f a in let b := f b in Some constr:(enc_sum $a $b)
  | _ => None
  end.
Ltac2 Set dec_container := fun f a =>
  match! a with
  | list ?a => let a := f a in Some constr:(dec_list $a)
  | option ?a => let a := f a in Some constr:(dec_option $a)
  | prod ?a ?b => let a := f a in let b := f b in Some constr:(dec_prod $a $b)
  | sum ?a ?b => let a := f a in let b := f b in Some constr:(dec_sum $a $b)
  | _ => None
  end.
Ltac2 Set rt_container := fun f a =>
  match! a with
  | list ?a => let a := f a in Some constr:(rt_list _ _ $a)
  | option ?a => let a := f a in Some constr:(rt_option _ _ $a)
  | prod ?a ?b => let a := f a in let b := f b in Some constr:(rt_prod _ _ $a _ _ $b)
  | sum ?a ?b => let a := f a in let b := f b in Some constr:(rt_sum _ _ $a _ _ $b)
  | _ => None
  end.

(** [Countable A] for a type [A] that is not recursive: the types of the
    arguments of its constructors are countable, or containers of countable
    types. *)
Ltac solve_countable :=
  lazymatch goal with
  | |- Countable ?A =>
      let e := constr:(ltac:(enc) : A -> tree) in
      let d := constr:(ltac:(dec) : tree -> option A) in
      refine (inj_countable e d _); abstract rt
  end.

End codec.

(** ** The types of the arguments *)
#[export] Instance OverloadableOperator_countable : Countable OverloadableOperator.
Proof. codec.solve_countable. Qed.
#[export] Instance function_qualifiers_countable : Countable function_qualifiers.t.
Proof. codec.solve_countable. Qed.
#[export] Instance cast_style_countable : Countable cast_style.t.
Proof. codec.solve_countable. Qed.
#[export] Instance attr_countable : Countable attr.t.
Proof. codec.solve_countable. Qed.
#[export] Instance dispatch_type_countable : Countable dispatch_type.
Proof. codec.solve_countable. Qed.
#[export] Instance new_form_countable : Countable new_form.
Proof. codec.solve_countable. Qed.
#[export] Instance SwitchBranch_countable : Countable SwitchBranch.
Proof. codec.solve_countable. Qed.
#[export] Instance temp_owner_countable : Countable temp_owner.
Proof. codec.solve_countable. Qed.
#[export] Instance literal_string_countable : Countable literal_string.t.
Proof. codec.solve_countable. Qed.

(** Floating-point values: the binary value has a proof, so the code is that of [B2FF]. *)
#[export] Instance full_float_countable : Countable full_float.
Proof. codec.solve_countable. Qed.
#[export] Instance float_car_countable ft : Countable (float_type.car ft).
Proof.
  refine (inj_countable (B2FF _ _)
    (fun f => match Bool.bool_dec (valid_binary _ _ f) true with
              | left H => Some (FF2B _ _ f H)
              | right _ => None
              end) _).
  abstract (intros x; case Bool.bool_dec => H; [by rewrite FF2B_B2FF|]; by destruct H; apply valid_binary_B2FF).
Qed.

#[export] Instance atomic_name_countable : Countable atomic_name.
Proof.
  refine (inj_countable
    (fix go (x : atomic_name) : codec.tree := ltac:(revert x; codec.enc))
    (fix go (x : codec.tree) : option atomic_name := ltac:(revert x; codec.dec)) _).
  fix go 1. codec.rt.
Qed.

Module syntax_codec.
Import codec.

(** ** The containers of the syntax *)
Section containers.
  Context {A B C : Set}.
  Context (enc1 : A -> tree) (dec1 : tree -> option A) (rt1 : forall x, dec1 (enc1 x) = Some x).
  Context (enc2 : B -> tree) (dec2 : tree -> option B) (rt2 : forall x, dec2 (enc2 x) = Some x).
  Context (enc3 : C -> tree) (dec3 : tree -> option C) (rt3 : forall x, dec3 (enc3 x) = Some x).

  Let enc_kind : param_kind_ A -> tree :=
    fix go (x : param_kind_ A) := ltac:(revert x; enc).
  Let dec_kind : tree -> option (param_kind_ A) :=
    fix go (x : tree) := ltac:(revert x; dec).
  Let rt_kind : forall x, dec_kind (enc_kind x) = Some x :=
    fix go (x : param_kind_ A) := ltac:(revert x; rt).

  Let enc_origin : signature_origin_ A -> tree := ltac:(enc).
  Let dec_origin : tree -> option (signature_origin_ A) := ltac:(dec).
  Let rt_origin : forall x, dec_origin (enc_origin x) = Some x := ltac:(rt).

  Definition enc_signature : signature_ A -> tree := ltac:(enc).
  Definition dec_signature : tree -> option (signature_ A) := ltac:(dec).
  Definition rt_signature : forall x, dec_signature (enc_signature x) = Some x := ltac:(rt).

  Definition enc_function_type : function_type_ A -> tree := ltac:(enc).
  Definition dec_function_type : tree -> option (function_type_ A) := ltac:(dec).
  Definition rt_function_type : forall x, dec_function_type (enc_function_type x) = Some x := ltac:(rt).

  Definition enc_operator_impl : operator_impl.t A B -> tree := ltac:(enc).
  Definition dec_operator_impl : tree -> option (operator_impl.t A B) := ltac:(dec).
  Definition rt_operator_impl : forall x, dec_operator_impl (enc_operator_impl x) = Some x := ltac:(rt).

  Definition enc_new_cleanup : new_cleanup.t A B -> tree := ltac:(enc).
  Definition dec_new_cleanup : tree -> option (new_cleanup.t A B) := ltac:(dec).
  Definition rt_new_cleanup : forall x, dec_new_cleanup (enc_new_cleanup x) = Some x := ltac:(rt).

  Definition enc_Handler : Handler_ A B C -> tree := ltac:(enc).
  Definition dec_Handler : tree -> option (Handler_ A B C) := ltac:(dec).
  Definition rt_Handler : forall x, dec_Handler (enc_Handler x) = Some x := ltac:(rt).

End containers.

Ltac2 Set enc_container as old := fun f a =>
  match! a with
  | signature_ ?a => let a := f a in Some constr:(enc_signature $a)
  | function_type_ ?a => let a := f a in Some constr:(enc_function_type $a)
  | operator_impl.t ?a ?b =>
      let a := f a in let b := f b in Some constr:(enc_operator_impl $a $b)
  | new_cleanup.t ?a ?b =>
      let a := f a in let b := f b in Some constr:(enc_new_cleanup $a $b)
  | Handler_ ?a ?b ?c =>
      let a := f a in let b := f b in let c := f c in
      Some constr:(enc_Handler $a $b $c)
  | MethodRef_ ?a ?b ?c => Some (f constr:((($a * dispatch_type * $b) + $c)%type))
  | _ => old f a
  end.
Ltac2 Set dec_container as old := fun f a =>
  match! a with
  | signature_ ?a => let a := f a in Some constr:(dec_signature $a)
  | function_type_ ?a => let a := f a in Some constr:(dec_function_type $a)
  | operator_impl.t ?a ?b =>
      let a := f a in let b := f b in Some constr:(dec_operator_impl $a $b)
  | new_cleanup.t ?a ?b =>
      let a := f a in let b := f b in Some constr:(dec_new_cleanup $a $b)
  | Handler_ ?a ?b ?c =>
      let a := f a in let b := f b in let c := f c in
      Some constr:(dec_Handler $a $b $c)
  | MethodRef_ ?a ?b ?c => Some (f constr:((($a * dispatch_type * $b) + $c)%type))
  | _ => old f a
  end.
Ltac2 Set rt_container as old := fun f a =>
  match! a with
  | signature_ ?a => let a := f a in Some constr:(rt_signature _ _ $a)
  | function_type_ ?a => let a := f a in Some constr:(rt_function_type _ _ $a)
  | operator_impl.t ?a ?b =>
      let a := f a in let b := f b in Some constr:(rt_operator_impl _ _ $a _ _ $b)
  | new_cleanup.t ?a ?b =>
      let a := f a in let b := f b in Some constr:(rt_new_cleanup _ _ $a _ _ $b)
  | Handler_ ?a ?b ?c =>
      let a := f a in let b := f b in let c := f c in
      Some constr:(rt_Handler _ _ $a _ _ $b _ _ $c)
  | MethodRef_ ?a ?b ?c => Some (f constr:((($a * dispatch_type * $b) + $c)%type))
  | _ => old f a
  end.

(** ** The mutually recursive types *)
Fixpoint enc_name (x : name) {struct x} : tree := ltac:(revert x; enc)
with enc_temp_arg (x : temp_arg) {struct x} : tree := ltac:(revert x; enc)
with enc_type (x : type) {struct x} : tree := ltac:(revert x; enc)
with enc_Expr (x : Expr) {struct x} : tree := ltac:(revert x; enc)
with enc_Stmt (x : Stmt) {struct x} : tree := ltac:(revert x; enc)
with enc_VarDecl (x : VarDecl) {struct x} : tree := ltac:(revert x; enc)
with enc_BindingDecl (x : BindingDecl) {struct x} : tree := ltac:(revert x; enc)
with enc_Cast (x : Cast) {struct x} : tree := ltac:(revert x; enc).

Fixpoint dec_name (x : tree) {struct x} : option name := ltac:(revert x; dec)
with dec_temp_arg (x : tree) {struct x} : option temp_arg := ltac:(revert x; dec)
with dec_type (x : tree) {struct x} : option type := ltac:(revert x; dec)
with dec_Expr (x : tree) {struct x} : option Expr := ltac:(revert x; dec)
with dec_Stmt (x : tree) {struct x} : option Stmt := ltac:(revert x; dec)
with dec_VarDecl (x : tree) {struct x} : option VarDecl := ltac:(revert x; dec)
with dec_BindingDecl (x : tree) {struct x} : option BindingDecl := ltac:(revert x; dec)
with dec_Cast (x : tree) {struct x} : option Cast := ltac:(revert x; dec).

Fixpoint rt_name (x : name) {struct x} : dec_name (enc_name x) = Some x
with rt_temp_arg (x : temp_arg) {struct x} : dec_temp_arg (enc_temp_arg x) = Some x
with rt_type (x : type) {struct x} : dec_type (enc_type x) = Some x
with rt_Expr (x : Expr) {struct x} : dec_Expr (enc_Expr x) = Some x
with rt_Stmt (x : Stmt) {struct x} : dec_Stmt (enc_Stmt x) = Some x
with rt_VarDecl (x : VarDecl) {struct x} : dec_VarDecl (enc_VarDecl x) = Some x
with rt_BindingDecl (x : BindingDecl) {struct x} : dec_BindingDecl (enc_BindingDecl x) = Some x
with rt_Cast (x : Cast) {struct x} : dec_Cast (enc_Cast x) = Some x.
Proof.
  - revert x; rt.
  - revert x; rt.
  - revert x; rt.
  - revert x; rt.
  - revert x; rt.
  - revert x; rt.
  - revert x; rt.
  - revert x; rt.
Qed.

End syntax_codec.

#[export] Instance name_countable : Countable name.
Proof. exact (inj_countable syntax_codec.enc_name syntax_codec.dec_name syntax_codec.rt_name). Qed.
#[export] Instance temp_arg_countable : Countable temp_arg.
Proof. exact (inj_countable syntax_codec.enc_temp_arg syntax_codec.dec_temp_arg syntax_codec.rt_temp_arg). Qed.
#[export] Instance type_countable : Countable type.
Proof. exact (inj_countable syntax_codec.enc_type syntax_codec.dec_type syntax_codec.rt_type). Qed.
#[export] Instance Expr_countable : Countable Expr.
Proof. exact (inj_countable syntax_codec.enc_Expr syntax_codec.dec_Expr syntax_codec.rt_Expr). Qed.
#[export] Instance Stmt_countable : Countable Stmt.
Proof. exact (inj_countable syntax_codec.enc_Stmt syntax_codec.dec_Stmt syntax_codec.rt_Stmt). Qed.
#[export] Instance VarDecl_countable : Countable VarDecl.
Proof. exact (inj_countable syntax_codec.enc_VarDecl syntax_codec.dec_VarDecl syntax_codec.rt_VarDecl). Qed.

(** ** Declarations *)
#[export] Instance LayoutInfo_countable : Countable LayoutInfo.
Proof. codec.solve_countable. Qed.
#[export] Instance Member_countable : Countable Member.
Proof. codec.solve_countable. Qed.
#[export] Instance Union_countable : Countable Union.
Proof. codec.solve_countable. Qed.
#[export] Instance LayoutType_countable : Countable LayoutType.
Proof. codec.solve_countable. Qed.
#[export] Instance Struct_countable : Countable Struct.
Proof. codec.solve_countable. Qed.
#[export] Instance VStruct_countable : Countable VStruct.
Proof. codec.solve_countable. Qed.
#[export] Instance exception_spec_countable : Countable exception_spec.t.
Proof. codec.solve_countable. Qed.
#[export] Instance FunctionBody_countable : Countable FunctionBody.
Proof. codec.solve_countable. Qed.
#[export] Instance Func_countable : Countable Func.
Proof. codec.solve_countable. Qed.
#[export] Instance OrDefault_countable (A : Set) `{Countable A} : Countable (OrDefault A).
Proof. codec.solve_countable. Qed.
#[export] Instance Method_countable : Countable Method.
Proof. codec.solve_countable. Qed.
#[export] Instance InitPath_countable : Countable InitPath.
Proof. codec.solve_countable. Qed.
#[export] Instance Initializer_countable : Countable Initializer.
Proof. codec.solve_countable. Qed.
#[export] Instance Ctor_countable : Countable Ctor.
Proof. codec.solve_countable. Qed.
#[export] Instance Dtor_countable : Countable Dtor.
Proof. codec.solve_countable. Qed.
#[export] Instance BitfieldInfo_countable : Countable BitfieldInfo.
Proof. codec.solve_countable. Qed.
#[export] Instance Opaque_countable : Countable Opaque.
Proof. codec.solve_countable. Qed.
#[export] Instance GlobDecl_countable : Countable GlobDecl.
Proof. codec.solve_countable. Qed.
#[export] Instance global_init_countable : Countable global_init.t.
Proof. codec.solve_countable. Qed.
#[export] Instance ObjValue_countable : Countable ObjValue.
Proof. codec.solve_countable. Qed.
#[export] Instance long_bits_countable : Countable abi.long_bits.
Proof. codec.solve_countable. Qed.
#[export] Instance endian_countable : Countable endian.
Proof. codec.solve_countable. Qed.
#[export] Instance lang_version_countable : Countable lang_version.t.
Proof. codec.solve_countable. Qed.
#[export] Instance abi_countable : Countable abi.t.
Proof. codec.solve_countable. Qed.
