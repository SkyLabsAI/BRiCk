Require Import Stdlib.Lists.List.
Require Import skylabs.lang.cpp.syntax.
Import ListNotations.
Require Import agree.
Require va_elab va_elab_bodies.

(** The constructors of [VA] keep the body of clang. *)
Eval vm_compute in select Body va_elab.source va_elab_bodies.source.

Example va_exact : exact va_elab.source va_elab_bodies.source.
Proof. vm_compute. repeat split; reflexivity. Qed.
