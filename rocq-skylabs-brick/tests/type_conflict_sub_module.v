Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.semantics.sub_module.

(** * Appending and prepending code, and [sub_module]

In a named namespace cpp2v can name an unnamed record after its first
named field. If an earlier record already has that name, the later record
uses its index. All blocks of a reopened namespace form one
naming context.

Appending a namespace block preserves the names in earlier blocks.
Prepending a block can change which record gets a field-based name.

These examples do not establish a general composition property. *)

cpp.prog a prog cpp:{{
  namespace N { struct { int a; } *p; }
}}.

(** ** No collision: appending and prepending preserve [sub_module] *)

cpp.prog a_c prog cpp:{{
  namespace N { struct { int a; } *p; }
  namespace N { struct { char c; } *r; }
}}.

cpp.prog c_a prog cpp:{{
  namespace N { struct { char c; } *r; }
  namespace N { struct { int a; } *p; }
}}.

Example append_unrelated : bool_decide (sub_module a a_c) = true.
Proof. vm_compute. reflexivity. Qed.

Example prepend_unrelated : bool_decide (sub_module a c_a) = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Colliding definitions get distinct names

Two distinct unnamed records with first field [a] in separate blocks are not
merged, even when their definitions agree. The later one uses its index. *)

cpp.prog a_a prog cpp:{{
  namespace N { struct { int a; } *p; }
  namespace N { struct { int a; } *p2; }
}}.

cpp.prog a_b prog cpp:{{
  namespace N { struct { int a; } *p; }
  namespace N { struct { long a; } *q; }
}}.

cpp.prog b_a prog cpp:{{
  namespace N { struct { long a; } *q; }
  namespace N { struct { int a; } *p; }
}}.

Definition variable_type (tu : translation_unit) (n : name) : option type :=
  type_of_value <$> tu.(symbols) !! n.

Definition fallback_pointer : type :=
  "N::[]@1*"%cpp_type.

Example compatible_distinct :
  variable_type a_a "N::p2"%cpp_name = Some fallback_pointer.
Proof. vm_compute. reflexivity. Qed.

Example append_compatible : bool_decide (sub_module a a_a) = true.
Proof. vm_compute. reflexivity. Qed.

Example append_conflict_distinct :
  variable_type a_b "N::q"%cpp_name = Some fallback_pointer.
Proof. vm_compute. reflexivity. Qed.

Example append_conflict : bool_decide (sub_module a a_b) = true.
Proof. vm_compute. reflexivity. Qed.

(** Prepending the colliding block gives [N::.a] to the other record. *)
Example prepend_conflict_renamed :
  variable_type b_a "N::p"%cpp_name = Some fallback_pointer.
Proof. vm_compute. reflexivity. Qed.

Example prepend_conflict : bool_decide (sub_module a b_a) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Prepending a block changes the index of the second record. *)

cpp.prog fallback prog cpp:{{
  namespace N { struct { int a; } *p; struct { long a; } *q; }
}}.

cpp.prog fallback_append prog cpp:{{
  namespace N { struct { int a; } *p; struct { long a; } *q; }
  namespace N { struct {} *seed; }
}}.

cpp.prog fallback_prepend prog cpp:{{
  namespace N { struct {} *seed; }
  namespace N { struct { int a; } *p; struct { long a; } *q; }
}}.

Example fallback_q_type :
  variable_type fallback "N::q"%cpp_name = Some fallback_pointer.
Proof. vm_compute. reflexivity. Qed.

Example fallback_append_q_type :
  variable_type fallback_append "N::q"%cpp_name = Some fallback_pointer.
Proof. vm_compute. reflexivity. Qed.

Example fallback_prepend_q_type :
  variable_type fallback_prepend "N::q"%cpp_name = Some "N::[]@2*"%cpp_type.
Proof. vm_compute. reflexivity. Qed.

Example append_after_fallback :
  bool_decide (sub_module fallback fallback_append) = true.
Proof. vm_compute. reflexivity. Qed.

Example prepend_before_fallback :
  bool_decide (sub_module fallback fallback_prepend) = false.
Proof. vm_compute. reflexivity. Qed.
