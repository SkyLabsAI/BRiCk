(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** cpp2v prints [Defaulted] for a defaulted copy or move constructor of a
    struct that the program does not use, if its function
    [brickDefinesDefaulted] (in <<PrintDecl.cpp>>) accepts the definition that
    clang made. With <<--keep-checked-bodies>>, cpp2v prints the body of clang
    for these constructors.

    The functions below compare a translation unit [tu] with the same
    translation unit with the bodies of clang, [tu']. For a [Defaulted]
    constructor, [wp_ctor] runs the initializer list
    [defaulted_copy.inits]. *)

From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax.

(** The initializer list that [wp_ctor] runs for constructor [c], if its body
    is [Defaulted] and its class is a struct. *)
Definition synth (tu : translation_unit) (c : Ctor) : option (list Initializer) :=
  match tu.(types) !! c.(c_class) with
  | Some (Gstruct s) => defaulted_copy.inits tu c.(c_class) s c.(c_params)
  | _ => None
  end.

(** The initializer list of clang for the defaulted constructor [n]. The
    body of clang is empty. *)
Definition clang (tu' : translation_unit) (n : name) : option (list Initializer) :=
  match tu'.(symbols) !! n with
  | Some (Oconstructor c) =>
    match c.(c_body) with
    | Some (CompilerProvided (inits, Sseq [])) => Some inits
    | _ => None
    end
  | _ => None
  end.

(** The kind of a defaulted copy or move constructor of a struct in [tu], if
    clang defined it in [tu']. *)
Variant kind : Set :=
| Agree        (* [Defaulted]: [wp_ctor] runs the list of clang *)
| Unsupported  (* [Defaulted]: [wp_ctor] does not support it *)
| Differ       (* [Defaulted]: [wp_ctor] runs another list *)
| Body         (* the body of clang: [Defaulted] is not supported, or has another list *)
| Missed       (* the body of clang: [Defaulted] has the same list *)
| Other.       (* another function *)

Definition classify (tu tu' : translation_unit) (n : name) (o : ObjValue) : kind :=
  match o, clang tu' n with
  | Oconstructor c, Some l' =>
    match tu.(types) !! c.(c_class), c.(c_params) with
    | Some (Gstruct _), [_] =>
      match c.(c_body), synth tu c with
      | Some Defaulted, None => Unsupported
      | Some Defaulted, Some l => if bool_decide (l = l') then Agree else Differ
      | Some (CompilerProvided _), l =>
        if bool_decide (l = Some l') then Missed else Body
      | _, _ => Other
      end
    | _, _ => Other
    end
  | _, _ => Other
  end.

#[local] Instance kind_eq_dec : EqDecision kind.
Proof. solve_decision. Defined.

(** The constructors of [tu] of kind [k]. *)
Definition select (k : kind) (tu tu' : translation_unit) : list name :=
  List.flat_map (fun '(n, o) =>
    if bool_decide (classify tu tu' n o = k) then [n] else [])
    (map_to_list tu.(symbols)).

(** [Defaulted] is right in [tu]: where cpp2v prints it for a constructor
    that clang defined, [wp_ctor] runs the initializer list of clang. *)
Definition right (tu tu' : translation_unit) : Prop :=
  select Unsupported tu tu' = [] /\ select Differ tu tu' = [].

(** [Defaulted] is exact in [tu]: cpp2v prints it for a constructor that
    clang defined if and only if [wp_ctor] runs the initializer list of
    clang. This holds if the program uses none of these constructors (cpp2v
    always prints the body of a constructor that the program uses). *)
Definition exact (tu tu' : translation_unit) : Prop :=
  right tu tu' /\ select Missed tu tu' = [].
