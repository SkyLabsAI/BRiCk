Require Import Stdlib.Lists.List.
Require Import skylabs.lang.cpp.syntax.
Require Import agree.
Require std_elab std_elab_bodies.

Example elab_right : right std_elab.source std_elab_bodies.source.
Proof. vm_compute. split; reflexivity. Qed.

(** The check is not empty. The numbers depend on the version of the
    library, so this test does not print them. *)
Example many_agree :
  Nat.ltb 100 (length (select Agree std_elab.source std_elab_bodies.source)) = true.
Proof. vm_compute. reflexivity. Qed.
