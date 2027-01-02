Require Import skylabs.lang.cpp.semantics.
Require test.test_cpp.

Set Default Goal Selector "!".

(** The bases of [Derived<int>] have a definition. *)
Example bases_are_defined :
  match test_cpp.source.(types) !! "Derived<int>"%cpp_name with
  | Some (Gstruct s) =>
      map (fun b => match test_cpp.source.(types) !! b.1 with
                    | Some (Gstruct _) => true
                    | _ => false
                    end) s.(s_bases)
  | _ => []
  end = [true].
Proof. vm_compute. reflexivity. Qed.

(** The functions that the initializers call are in the unit. *)
Example initializers_are_closed :
  map (fun f => bool_decide (is_Some (test_cpp.source.(symbols) !! f)))
    ["template <class> helper<int>() -> $0"; "in_class()"]%cpp_name = [true; true].
Proof. vm_compute. reflexivity. Qed.
