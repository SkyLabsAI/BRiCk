Require Import skylabs.lang.cpp.semantics.
Require test.test_cpp.

Set Default Goal Selector "!".

Example types_are_defined :
  map (fun n => bool_decide (is_Some (test_cpp.source.(types) !! n)))
    ["lib::S"; "lib::Ptr"; "lib::Int"; "lib::Color"]%cpp_name =
  [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

(** [using lib::function] keeps the whole overload set, and nothing else. *)
Example functions_are_declared :
  map (fun f => bool_decide (is_Some (test_cpp.source.(symbols) !! f)))
    ["lib::function(int)"; "lib::function(long)"; "lib::unused(int)"]%cpp_name =
  [true; true; false].
Proof. vm_compute. reflexivity. Qed.
