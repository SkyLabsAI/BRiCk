Require Import skylabs.prelude.prelude.
Require Import skylabs.lang.cpp.syntax skylabs.lang.cpp.semantics.

Require test.inc_hpp.
Require test.src_cpp.
Require test.inc_14_hpp.
Require test.src_14_cpp.

(** The symbols of [hdr] that are not below the symbol in [src]. *)
Definition mismatches (hdr src : translation_unit) : list obj_name :=
  (fun kv => kv.1) <$> List.filter
    (fun kv => match src.(symbols) !! kv.1 with
               | Some v => negb (ObjValue_le kv.2 v)
               | None => true
               end) (map_to_list hdr.(symbols)).

(** The name of the conversion function keeps the declared placeholder. The
    header unit has it only if Clang deduces the type there, which depends on
    the versions of Clang and C++. *)
Definition conversion : obj_name := "Box<int>::operator auto() const"%cpp_name.
Example has_conversion :
  bool_decide (src_cpp.source.(symbols) !! conversion = None \/
               src_14_cpp.source.(symbols) !! conversion = None) = false.
Proof. vm_compute. reflexivity. Qed.

(** The symbols that [src] has and [hdr] does not have, without [conversion]. *)
Definition only_in (src hdr : translation_unit) : list obj_name :=
  (fun kv => kv.1) <$> List.filter
    (fun kv => bool_decide (kv.1 <> conversion /\ hdr.(symbols) !! kv.1 = None))
    (map_to_list src.(symbols)).

Definition vars : list obj_name :=
  [ "View::conf"; "View::n"; "View::si"; "View::ce"; "cx"; "S<int>::npos"
  ; "S2<int>::x"; "vt<int>" ]%cpp_name.

Definition entries (hdr src : translation_unit) :=
  (fun n => (n, hdr.(symbols) !! n, src.(symbols) !! n)) <$> vars.

(** C++17 *)
Eval vm_compute in mismatches inc_hpp.source src_cpp.source.
Eval vm_compute in entries inc_hpp.source src_cpp.source.
Eval vm_compute in only_in src_cpp.source inc_hpp.source.
Example sub_module_17 : bool_decide (sub_module inc_hpp.source src_cpp.source) = true.
Proof. vm_compute. reflexivity. Qed.

(** C++14 *)
Eval vm_compute in mismatches inc_14_hpp.source src_14_cpp.source.
Eval vm_compute in entries inc_14_hpp.source src_14_cpp.source.
Eval vm_compute in only_in src_14_cpp.source inc_14_hpp.source.
Example sub_module_14 : bool_decide (sub_module inc_14_hpp.source src_14_cpp.source) = true.
Proof. vm_compute. reflexivity. Qed.
