Require Import skylabs.lang.cpp.semantics.
Require test.test_cpp.

Set Default Goal Selector "!".

#[local] Definition present : list obj_name -> list bool :=
  map (fun n => bool_decide (is_Some (test_cpp.source.(symbols) !! n))).

Example emitted :
  present ["lib::dynamic"; "lib::constant"; "lib::internal_dynamic";
           "lib::inline_dynamic"; "lib::object"; "lib::Owner::member_dynamic";
           "lib::init()"; "lib::Object::Object()"]%cpp_name =
  [true; true; true; true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

Example not_emitted :
  present ["lib::unused_const"; "lib::unused_static"; "lib::unused_inline";
           "lib::unused_extern"]%cpp_name =
  [false; false; false; false].
Proof. vm_compute. reflexivity. Qed.
