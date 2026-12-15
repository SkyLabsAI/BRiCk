Require Import Stdlib.Lists.List.
Require Import skylabs.lang.cpp.syntax.
Import ListNotations.
Set Printing Depth 10000.
Require Import agree.
Require cases_elab cases_elab_bodies cases_noelab cases_noelab_bodies.

(** With elaboration: the constructors that print as [Defaulted], and the
    ones that keep the body of clang. *)
Eval vm_compute in select Agree cases_elab.source cases_elab_bodies.source.
Eval vm_compute in select Body cases_elab.source cases_elab_bodies.source.

Example elab_exact : exact cases_elab.source cases_elab_bodies.source.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Without elaboration, cpp2v defines only the members that the program
    declares and that are not trivial, and the members that these need. *)
Eval vm_compute in select Agree cases_noelab.source cases_noelab_bodies.source.
Eval vm_compute in select Body cases_noelab.source cases_noelab_bodies.source.

Example noelab_exact : exact cases_noelab.source cases_noelab_bodies.source.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Without elaboration, cpp2v does not define a trivial constructor, and
    prints [Defaulted] for it. Compare these constructors with the bodies
    that clang makes with elaboration: [wp_ctor] runs the list of clang, or
    does not support the constructor. *)
Eval vm_compute in select Unsupported cases_noelab.source cases_elab_bodies.source.

Example noelab_no_other_list :
  select Differ cases_noelab.source cases_elab_bodies.source = [].
Proof. vm_compute. reflexivity. Qed.
