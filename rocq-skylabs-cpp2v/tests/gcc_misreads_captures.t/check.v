Require Import skylabs.iris.extra.bi.errors.
Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.syntax.supported.
Require test.test_cpp.

Set Default Goal Selector "!".
#[local] Set Warnings "-rewrite-rw".

Definition tu := test_cpp.source.

(** The functions with [attr.Gcc_misreads_captures]. *)
Definition misread (v : ObjValue) : bool :=
  if v is Ofunction f then attr.gcc_misreads_captures f.(f_attrs) else false.
Definition refused : list name :=
  List.map fst (List.filter (misread ∘ snd) (NM.elements tu.(symbols))).

(** The name of the function that contains the lambda. *)
Fixpoint outer (n : name) : list name :=
  match n with
  | Ninst n _ => outer n
  | Nscoped n' (Nfunction _ _ _) | Nscoped n' (Nop _ _ _) =>
      if outer n' is [] then [n] else outer n'
  | Nscoped n' _ => outer n'
  | Nglobal (Nfunction _ _ _) => [n]
  | _ => []
  end.
Eval vm_compute in List.flat_map outer refused.

(** The check of the supported features reports each of them. *)
Example reported :
  supported.walk.attr attr.Gcc_misreads_captures =
  [supported.walk.Gap supported.walk.Unsupported
     "lambda with its object by value: GCC reads the captures at a wrong address (BRiCk#861)"].
Proof. reflexivity. Qed.

(** The logic gives no specification to the body of such a lambda. *)
Lemma no_proof `{Σ : cpp_logic, σ : genv} f body args Q :
  f.(f_body) = Some (Impl body) ->
  attr.gcc_misreads_captures f.(f_attrs) = true ->
  wp_func tu f args Q |-- False.
Proof.
  intros Hbody Hattr. rewrite wp_func.unlock Hbody Hattr.
  apply UNSUPPORTED_elim.
Qed.
