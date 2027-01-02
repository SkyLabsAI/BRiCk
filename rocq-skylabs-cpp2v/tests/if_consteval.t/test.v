Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require test.test_cpp.

Definition body (n : name) : option Stmt :=
  match test_cpp.source.(symbols) !! n with
  | Some (Ofunction f) =>
      match f.(f_body) with Some (Impl s) => Some s | _ => None end
  | _ => None
  end.

Definition ret (n : Z) : Stmt := Sreturn (Some (Eint n Tint)).

(* The first statement of [Sif_consteval] is the one for an evaluation at
   compile time. *)
Example consteval_else :
  body "consteval_else()"%cpp_name = Some (Sseq [Sif_consteval (Sseq [ret 1]) (Sseq [ret 2])]).
Proof. vm_compute. reflexivity. Qed.
Example not_consteval_else :
  body "not_consteval_else()"%cpp_name = Some (Sseq [Sif_consteval (Sseq [ret 2]) (Sseq [ret 1])]).
Proof. vm_compute. reflexivity. Qed.
Example consteval_only :
  body "consteval_only()"%cpp_name = Some (Sseq [Sif_consteval (Sseq [ret 1]) Sskip; ret 3]).
Proof. vm_compute. reflexivity. Qed.
Example not_consteval_only :
  body "not_consteval_only()"%cpp_name = Some (Sseq [Sif_consteval Sskip (Sseq [ret 1]); ret 3]).
Proof. vm_compute. reflexivity. Qed.
Example not_keyword : body "not_keyword()"%cpp_name = body "not_consteval_else()"%cpp_name.
Proof. vm_compute. reflexivity. Qed.
Example in_template : body "template <int> in_template<0>() -> int"%cpp_name = body "not_consteval_else()"%cpp_name.
Proof. vm_compute. reflexivity. Qed.
