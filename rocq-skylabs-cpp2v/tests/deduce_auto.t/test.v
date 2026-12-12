Require Import skylabs.prelude.prelude.
Require Import skylabs.lang.cpp.syntax skylabs.lang.cpp.semantics.

Require test.inc_hpp.
Require test.src_cpp.
Require test.inc_20_hpp.
Require test.src_20_cpp.
Require test.spec_hpp.
Require test.spec_cpp.

(** The symbols of [hdr] that are not below the symbol in [src]. *)
Definition mismatches (hdr src : translation_unit) : list obj_name :=
  (fun kv => kv.1) <$> List.filter
    (fun kv => match src.(symbols) !! kv.1 with
               | Some v => negb (ObjValue_le kv.2 v)
               | None => true
               end) (map_to_list hdr.(symbols)).

(** The symbols that [a] has and [b] does not have. *)
Definition only_in (a b : translation_unit) : list obj_name :=
  (fun kv => kv.1) <$> List.filter
    (fun kv => bool_decide (b.(symbols) !! kv.1 = None))
    (map_to_list a.(symbols)).

(** The return type of a function, and whether the unit defines it. *)
Definition signature (v : ObjValue) : option (type * bool) :=
  match v with
  | Ofunction f => Some (f.(f_return), ObjValue_is_definition v)
  | Omethod m => Some (m.(m_return), ObjValue_is_definition v)
  | _ => None
  end.

Definition fns : list obj_name :=
  [ "Box<int>::h() const"; "Box<int>::bad() const"; "Box<int>::good() const"
  ; "Box<int>::rec() const" ]%cpp_name.

Definition signatures (hdr src : translation_unit) :=
  (fun n => (n, hdr.(symbols) !! n ≫= signature, src.(symbols) !! n ≫= signature))
    <$> fns.

(** The failed instantiation of [rec] leaves no class [Box<Box<int>>]. *)
Definition nested (tu : translation_unit) : bool :=
  bool_decide (tu.(types) !! "Box<Box<int>>"%cpp_name = None).

(** C++17. The header unit has no symbol that [src] does not have: no
    instance that the instantiations of [bad] and [rec] made stays. *)
Eval vm_compute in mismatches inc_hpp.source src_cpp.source.
Eval vm_compute in only_in inc_hpp.source src_cpp.source.
Eval vm_compute in only_in src_cpp.source inc_hpp.source.
Eval vm_compute in signatures inc_hpp.source src_cpp.source.
Eval vm_compute in (nested inc_hpp.source, nested src_cpp.source).
Example sub_module_17 : bool_decide (sub_module inc_hpp.source src_cpp.source) = true.
Proof. vm_compute. reflexivity. Qed.

(** C++20 *)
Eval vm_compute in mismatches inc_20_hpp.source src_20_cpp.source.
Eval vm_compute in only_in inc_20_hpp.source src_20_cpp.source.
Eval vm_compute in only_in src_20_cpp.source inc_20_hpp.source.
Eval vm_compute in signatures inc_20_hpp.source src_20_cpp.source.
Eval vm_compute in (nested inc_20_hpp.source, nested src_20_cpp.source).
Example sub_module_20 : bool_decide (sub_module inc_20_hpp.source src_20_cpp.source) = true.
Proof. vm_compute. reflexivity. Qed.

(** A known limitation: the header unit has [Box2<int>::get] with the return
    type [int] from the template, and [spec] has the explicit specialization
    with the return type [long]. Thus [sub_module] does not hold. *)
Eval vm_compute in mismatches spec_hpp.source spec_cpp.source.
Example not_sub_module_spec :
  bool_decide (sub_module spec_hpp.source spec_cpp.source) = false.
Proof. vm_compute. reflexivity. Qed.
