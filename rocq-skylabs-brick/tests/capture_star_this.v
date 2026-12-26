Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** A lambda that captures [*this] by copy stores a copy of the object in the
    field [field_name.CaptureThis]. [this] in the body of the lambda is the
    address of this field (<https://eel.is/c++draft/expr.prim.lambda.capture#11>).
    A capture of [this] stores a pointer, and the body reads the pointer. *)
cpp.prog source flags "-std=c++17" prog cpp:{{
  struct S {
    int x;
    int by_copy() {
      auto c = [*this]() { return x; };
      return c();
    }
    int by_copy_mutable() {
      auto c = [*this]() mutable { return x; };
      return c();
    }
    int by_copy_const() const {
      auto c = [*this]() { return x; };
      return c();
    }
    int by_pointer() {
      auto c = [this]() { return x; };
      return c();
    }
  };
}}.

Definition field_types (cls : name) : list (field_name * type) :=
  match source.(types) !! cls with
  | Some (Gstruct s) => (fun m => (m.(mem_name), m.(mem_type))) <$> s.(s_fields)
  | _ => []
  end.

Goal field_types "S::by_copy()::@0" = [(field_name.CaptureThis, Tnamed "S")].
Proof. by vm_compute. Qed.

Goal field_types "S::by_copy_mutable()::@0" = [(field_name.CaptureThis, Tnamed "S")].
Proof. by vm_compute. Qed.

Goal field_types "S::by_copy_const() const::@0" = [(field_name.CaptureThis, Qconst (Tnamed "S"))].
Proof. by vm_compute. Qed.

Goal field_types "S::by_pointer()::@0" = [(field_name.CaptureThis, Tptr (Tnamed "S"))].
Proof. by vm_compute. Qed.

(** The object expression of the member access [x] in the body <<return x;>>
    of a call operator. *)
Definition this_expr (op : name) : option Expr :=
  match source.(symbols) !! op with
  | Some (Omethod m) =>
      match m.(m_body) with
      | Some (UserDefined (Sseq [Sreturn (Some (Ecast Cl2r (Emember true e _ _ _)))])) => Some e
      | _ => None
      end
  | _ => None
  end.

(** The field of the closure class [cls], as a glvalue, in a call operator
    with the qualifiers [q]. *)
Definition capture_field (q : type_qualifiers) (cls : name) (ty : type) : Expr :=
  Emember true (Ethis (Tptr (tqualified q (Tnamed cls)))) field_name.CaptureThis false ty.

Goal this_expr "S::by_copy()::@0::operator()() const" =
  Some (Eaddrof (capture_field QC "S::by_copy()::@0" (Tnamed "S"))).
Proof. by vm_compute. Qed.

Goal this_expr "S::by_copy_mutable()::@0::operator()()" =
  Some (Eaddrof (capture_field QM "S::by_copy_mutable()::@0" (Tnamed "S"))).
Proof. by vm_compute. Qed.

Goal this_expr "S::by_copy_const() const::@0::operator()() const" =
  Some (Eaddrof (capture_field QC "S::by_copy_const() const::@0" (Qconst (Tnamed "S")))).
Proof. by vm_compute. Qed.

Goal this_expr "S::by_pointer()::@0::operator()() const" =
  Some (Ecast Cl2r (capture_field QC "S::by_pointer()::@0" (Tptr (Tnamed "S")))).
Proof. by vm_compute. Qed.

(** The types of [this] in the bodies: a pointer to the copy, with the
    qualifiers of the call operator and of the copy. *)
Goal decltype.check_tu source = trace.Success tt.
Proof. by vm_compute. Qed.
