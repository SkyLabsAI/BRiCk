Require Import skylabs.prelude.prelude.
Require Import skylabs.lang.cpp.syntax skylabs.lang.cpp.semantics.

Require test.inc_hpp.
Require test.src_cpp.
Require test.inc_14_hpp.
Require test.src_14_cpp.
Require test.inc_20_hpp.
Require test.src_20_cpp.

(** The symbols of [hdr] that are not below the symbol in [src]. *)
Definition mismatches (hdr src : translation_unit) : list obj_name :=
  (fun kv => kv.1) <$> List.filter
    (fun kv => match src.(symbols) !! kv.1 with
               | Some v => negb (ObjValue_le kv.2 v)
               | None => true
               end) (map_to_list hdr.(symbols)).

(** The symbols that [src] has and [hdr] does not have. [hdr] has no
    declaration of [later] and [twice<int>]: their bodies are not in [hdr], so
    clang cannot deduce their return types. Neither unit has an entry for
    [Box<int>::operator auto]: the name of a conversion function keeps the
    placeholder after deduction, and cpp2v prints it as [Tunsupported]. *)
Definition only_in (src hdr : translation_unit) : list obj_name :=
  (fun kv => kv.1) <$> List.filter
    (fun kv => bool_decide (hdr.(symbols) !! kv.1 = None))
    (map_to_list src.(symbols)).

Definition vars : list obj_name :=
  [ "View::conf"; "View::n"; "View::si"; "View::ce"; "cx"; "S<int>::npos"
  ; "S2<int>::x"; "vt<int>" ]%cpp_name.

Definition entries (hdr src : translation_unit) :=
  (fun n => (n, hdr.(symbols) !! n, src.(symbols) !! n)) <$> vars.

(** The return type of a function, and whether the unit defines it. *)
Definition signature (v : ObjValue) : option (type * bool) :=
  match v with
  | Ofunction f => Some (f.(f_return), ObjValue_is_definition v)
  | Omethod m => Some (m.(m_return), ObjValue_is_definition v)
  | _ => None
  end.

Definition fns : list obj_name :=
  [ "Box<int>::get() const"; "Box<int>::ref() const"; "Box<int>::get2() const"
  ; "Box<int>::inner() const"; "Box<int>::outer() const"
  ; "peek(const Box<int>&)" ]%cpp_name.

Definition signatures (hdr src : translation_unit) :=
  (fun n => (n, hdr.(symbols) !! n ≫= signature, src.(symbols) !! n ≫= signature))
    <$> fns.

(** C++17 *)
Eval vm_compute in mismatches inc_hpp.source src_cpp.source.
Eval vm_compute in entries inc_hpp.source src_cpp.source.
Eval vm_compute in only_in src_cpp.source inc_hpp.source.
Eval vm_compute in signatures inc_hpp.source src_cpp.source.
Example sub_module_17 : bool_decide (sub_module inc_hpp.source src_cpp.source) = true.
Proof. vm_compute. reflexivity. Qed.

(** C++14 *)
Eval vm_compute in mismatches inc_14_hpp.source src_14_cpp.source.
Eval vm_compute in entries inc_14_hpp.source src_14_cpp.source.
Eval vm_compute in only_in src_14_cpp.source inc_14_hpp.source.
Eval vm_compute in signatures inc_14_hpp.source src_14_cpp.source.
Example sub_module_14 : bool_decide (sub_module inc_14_hpp.source src_14_cpp.source) = true.
Proof. vm_compute. reflexivity. Qed.

(** C++20 *)
Eval vm_compute in mismatches inc_20_hpp.source src_20_cpp.source.
Eval vm_compute in only_in src_20_cpp.source inc_20_hpp.source.
Eval vm_compute in signatures inc_20_hpp.source src_20_cpp.source.
Example sub_module_20 : bool_decide (sub_module inc_20_hpp.source src_20_cpp.source) = true.
Proof. vm_compute. reflexivity. Qed.
