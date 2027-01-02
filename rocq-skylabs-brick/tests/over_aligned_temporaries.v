(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Temporaries of over-aligned classes

[alignas] on a class is standard C++, and GCC and Clang agree on its effect: the
alignment belongs to the class, so each object of the class has it, also a
temporary. So cpp2v prints these temporaries as those of other classes. Only the
typedefs that raise an alignment are errors (<<AlignedAttrs.hpp>>). *)

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu -w" prog cpp:{{
struct alignas(64) O { char x; O(char); O(const O &); ~O(); };
struct __attribute__((aligned(32))) A { int x; };
struct D : A { };
struct M { char c; O o; };
O make();
void lowO(const O &);
void lowOr(O &&);
void lowA(const A &);
void lowArray(const A (&)[2]);

void constructor() { lowO(O('a')); }
void conversion() { lowO('a'); }
void copy(O &o) { lowO(O(o)); }
void call() { lowO(make()); }
void rvalue() { lowOr(make()); }
void conditional(bool b) { lowO(b ? O('a') : O('b')); }
void aggregate() { lowA(A{5}); }
void base() { lowA(D{5}); }
void array() { lowArray({{1}, {2}}); }
void extended() { const O &r = make(); }
}}.

(** The size and the alignment of each class. *)
Goal (fun n => (source.(types) !! n ≫= GlobDecl_size_of source.(abi),
                source.(types) !! n ≫= GlobDecl_align_of source.(abi))) <$>
    ["O"; "A"; "D"; "M"]%cpp_name =
  [(Some 64%N, Some 64%N); (Some 32%N, Some 32%N);
   (Some 32%N, Some 32%N); (Some 128%N, Some 64%N)].
Proof. vm_compute. reflexivity. Qed.

(** The argument of the call in a function, or the initializer of its variable. *)
Definition arg (n : name) : option Expr :=
  if source.(symbols) !! n is Some (Ofunction f) then
    match f.(f_body) with
    | Some (Impl (Sseq [Sexpr (Eandclean (Ecall _ [e]))]))
    | Some (Impl (Sseq [Sexpr (Ecall _ [e])]))
    | Some (Impl (Sseq [Sdecl [Dvar _ _ (Some (Eandclean e))]])) => Some e
    | _ => None
    end
  else None.

(** The type of the temporary that [e] refers to, also through a conversion to a
    base class. The type has no alignment of its own ([Trealigned]). *)
Fixpoint temp_type (e : Expr) : option type :=
  match e with
  | Ecast (Cderived2base _ _) e => temp_type e
  | Ematerialize_temp e _ | Eextended_temp e _ _ => Some (erase_qualifiers (type_of e))
  | _ => None
  end.

Goal (fun n => arg n ≫= temp_type) <$>
    ["constructor()"; "conversion()"; "copy(O&)"; "call()"; "rvalue()"; "conditional(bool)";
     "extended()"; "aggregate()"; "base()"; "array()"]%cpp_name =
  Some <$> (replicate 7 "O" ++ ["A"; "D"; "A[2]"])%cpp_type.
Proof. vm_compute. reflexivity. Qed.
