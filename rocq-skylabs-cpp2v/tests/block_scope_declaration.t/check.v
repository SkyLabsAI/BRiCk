Require Import skylabs.lang.cpp.semantics.
Require test.test_cpp.

Set Default Goal Selector "!".

Example emitted :
  map (fun n => bool_decide (is_Some (test_cpp.source.(symbols) !! n)))
    ["n::function()"; "n::variable"]%cpp_name = [true; true].
Proof. vm_compute. reflexivity. Qed.
