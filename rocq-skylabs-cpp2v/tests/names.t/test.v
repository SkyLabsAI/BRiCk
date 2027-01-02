Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require skylabs.lang.cpp.syntax.supported.


Require test.test_cpp.
Require test.anonymous_cpp.

Eval vm_compute in supported.check.translation_unit test_cpp.source.

Definition is_Some {T} (a : option T) : Prop :=
  match a with
  | None => False
  | Some _ => True
  end.

(* check that the function exists *)
Definition run_closure : name :=
  "(template <class, class> run<int, nullptr_t>($0, $1) -> $0)::@0"%cpp_name.

Goal is_Some $ test_cpp.source.(symbols) !!
  Ninst (Nfunction (Nscoped run_closure (Nop OOCall))
           (Signature [Tparam "0"; Tint; Tnullptr] Ar_Definite function_qualifiers.Nc
             (SigTemplate (Some Tauto) [Ktype]))) [Atype Tlong].
Proof. exact I. Qed.

Definition type_exists (tu : translation_unit) (n : name) : Prop :=
  is_Some (tu.(types) !! n).

Definition field_exists (tu : translation_unit) (f : field) : Prop :=
  match f with
  | Nscoped nm f =>
      let has_field mems :=
        if List.existsb (fun m => bool_decide (m.(mem_name) = f)) mems then True else False in
      match tu.(types) !! nm with
      | Some (Gstruct s) => has_field s.(s_fields)
      | Some (Gunion u) => has_field u.(u_fields)
      | _ => False
      end
  | _ => False
  end.

Ltac solve_exists :=
  try solve [ vm_compute; exact I ];
  match goal with
  | |- ?G =>
      fail "Failed to solve " G
  end.


Succeed Example _0 : type_exists anonymous_cpp.source "C" := ltac:(solve_exists).
Succeed Example _0 : field_exists anonymous_cpp.source "C::_a" := ltac:(solve_exists).
Succeed Example _1 : type_exists anonymous_cpp.source "C::@_a" := ltac:(solve_exists).
Succeed Example _1 : field_exists anonymous_cpp.source "C::@_a::x" := ltac:(solve_exists).

Succeed Example _0 : field_exists anonymous_cpp.source "C::_b" := ltac:(solve_exists).
Succeed Example _2 : type_exists anonymous_cpp.source "C::@_b" := ltac:(solve_exists).
Succeed Example _2 : field_exists anonymous_cpp.source "C::@_b::x" := ltac:(solve_exists).
Succeed Example _2 : field_exists anonymous_cpp.source "C::@_b::y" := ltac:(solve_exists).

Succeed Example _3 : type_exists anonymous_cpp.source "D" := ltac:(solve_exists).
Succeed Example _4 : type_exists anonymous_cpp.source "D::.a" := ltac:(solve_exists).
Succeed Example _4 : field_exists anonymous_cpp.source "D::.a::a" := ltac:(solve_exists).
Succeed Example _4 : field_exists anonymous_cpp.source "D::.a::b" := ltac:(solve_exists).
Succeed Example _5 : type_exists anonymous_cpp.source "D::.a::@a" := ltac:(solve_exists).
Succeed Example _5 : field_exists anonymous_cpp.source "D::.a::@a::x" := ltac:(solve_exists).
Succeed Example _6 : type_exists anonymous_cpp.source "D::.a::@b" := ltac:(solve_exists).
Succeed Example _5 : field_exists anonymous_cpp.source "D::.a::@b::y" := ltac:(solve_exists).
