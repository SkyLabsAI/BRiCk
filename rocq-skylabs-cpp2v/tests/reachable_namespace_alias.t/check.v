Require Import skylabs.lang.cpp.parser.
Require Import test.test_cpp.

Set Default Goal Selector "!".

(** The body of the template [root] keeps the name [public_api::function], so
    the alias must still expand to the declaration in [api]. *)
Example dependent_call_alias_resolves :
  List.existsb (fun n => bool_decide (n = "api::function"%cpp_name))
    (alias_table.expand_aliases source.(namespace_aliases)
      "public_api::function"%cpp_name) = true.
Proof. vm_compute. reflexivity. Qed.

Example type_alias_resolves :
  bool_decide (is_Some
    (translation_unit.resolve_type source "public_api::Item"%cpp_name)) = true.
Proof. vm_compute. reflexivity. Qed.
