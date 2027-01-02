(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Structured bindings with less alignment than their type

A GNU attribute can lower the alignment of the object of a structured binding
declaration. With [__attribute__((aligned(1)))], Clang can put the object of
[l_value] below at an address that is not a multiple of 4. [Ddecompose] gives
the object the alignment of the type of its initializer, here 4, so it cannot
stand for such a declaration.

cpp2v prints the initializer of such a declaration as [Eunsupported], so that
no rule runs the declaration. An ordinary variable of a class type with this
attribute has the type [Tunsupported "under-aligned variable"]. *)

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
#define LOW __attribute__((aligned(1)))
namespace std {
  template <class T> struct tuple_size;
  template <unsigned long I, class T> struct tuple_element;
}
struct Pair { int a; int b; };
struct Tup {
  int a; int b;
  template <unsigned long I> int &get() { return I == 0 ? a : b; }
};
namespace std {
  template <> struct tuple_size<Tup> { static const unsigned long value = 2; };
  template <unsigned long I> struct tuple_element<I, Tup> { using type = int; };
}
Pair make();

// Less alignment than the type: unsupported.
int l_value() { LOW auto [x, y] = Pair{1, 2}; return x; }
int l_call() { LOW auto [x, y] = make(); return x; }
int l_copy(Pair &p) { LOW const auto [x, y] = p; return x; }
int l_two() { __attribute__((aligned(2))) auto [x, y] = Pair{1, 2}; return x; }
int l_array(int (&a)[2]) { LOW auto [x, y] = a; return x; }
int l_tuple(Tup &t) { LOW auto [x, y] = t; return x; }
int l_if() { if (LOW auto [x, y] = Pair{1, 2}; x < y) return x; return 0; }
int l_for() { int r = 0; for (LOW auto [x, y] = Pair{1, 2}; x < y; ++x) ++r; return r; }
template <class T> int l_template(T t) { LOW auto [x, y] = t; return x; }
template int l_template<Pair>(Pair);
template <int A> int l_template_align() {
  __attribute__((aligned(A))) auto [x, y] = Pair{1, 2}; return x;
}
template int l_template_align<1>();
template int l_template_align<8>(); // supported

// At least the alignment of the type: supported.
int s_plain() { auto [x, y] = Pair{1, 2}; return x; }
int s_same() { __attribute__((aligned(4))) auto [x, y] = Pair{1, 2}; return x; }
int s_more() { __attribute__((aligned(64))) auto [x, y] = Pair{1, 2}; return x; }
int s_array(int (&a)[2]) { auto [x, y] = a; return x; }
// The declaration allocates no object of type [Pair].
int s_ref(Pair &p) { LOW auto &[x, y] = p; return x; }
int s_cond(bool c, int (&a)[2], int (&b)[2]) { auto [x, y] = c ? a : b; return x; }
int s_throw(bool c, int (&a)[2]) { auto [x, y] = c ? a : throw 0; return x; }
}}.

Definition body_of (n : name) : option Stmt :=
  match source.(symbols) !! n with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl s) => Some s
      | _ => None
      end
  | _ => None
  end.

(** The structured binding declarations of a statement. *)
Fixpoint decomposed (s : Stmt) : list VarDecl :=
  match s with
  | Sseq ss => flat_map decomposed ss
  | Sdecl ds =>
      flat_map (fun d => if d is Ddecompose _ _ _ then [d] else []) ds
  | Sfor (Some init) _ _ _ _ | Sif (Some init) _ _ _ _ => decomposed init
  | _ => []
  end.

Definition decls (n : name) : list VarDecl :=
  if body_of n is Some s then decomposed s else [].

(** Their initializers. *)
Definition inits (n : name) : list Expr :=
  flat_map (fun d => if d is Ddecompose e _ _ then [e] else []) (decls n).

Definition refused (ty : type) : list Expr :=
  [Eunsupported "under-aligned structured binding declaration" ty].

(** Less alignment than the type: the initializer is unsupported. *)
Goal inits <$> ["l_value()"; "l_call()"; "l_copy(Pair&)"; "l_two()"; "l_array(int(&)[2])";
                "l_tuple(Tup&)"; "l_if()"; "l_for()"; "l_template<Pair>(Pair)";
                "l_template_align<1>()"]%cpp_name
     = refused <$> ["Pair"; "Pair"; "const Pair"; "Pair"; "int[2]";
                    "Tup"; "Pair"; "Pair"; "Pair"; "Pair"]%cpp_type.
Proof. vm_compute. reflexivity. Qed.

(** At least the alignment of the type: the initializer is printed, with the type of the object. *)
Goal (fun n => decltype_of_expr <$> inits n)
       <$> ["s_plain()"; "s_same()"; "s_more()"; "s_array(int(&)[2])"; "s_ref(Pair&)";
            "s_cond(bool, int(&)[2], int(&)[2])"; "s_throw(bool, int(&)[2])";
            "l_template_align<8>()"]%cpp_name
     = (fun ty => [ty])
       <$> ["Pair"; "Pair"; "Pair"; "int[2]"; "Pair&"; "int[2]"; "int[2]"; "Pair"]%cpp_type.
Proof. vm_compute. reflexivity. Qed.

(** The initializers have no unsupported part. *)
Definition unsupported (n : name) : option bool := has_unsupportedS <$> body_of n.

Goal unsupported <$> ["s_plain()"; "s_same()"; "s_more()"; "s_array(int(&)[2])";
                      "s_ref(Pair&)"; "s_cond(bool, int(&)[2], int(&)[2])";
                      "l_template_align<8>()"]%cpp_name
     = replicate 7 (Some false).
Proof. vm_compute. reflexivity. Qed.

(** The check for unsupported parts finds the refused declarations. *)
Goal unsupported <$> ["l_value()"; "l_array(int(&)[2])"; "l_if()"; "l_for()"]%cpp_name
     = replicate 4 (Some true).
Proof. vm_compute. reflexivity. Qed.

(** An attribute that does not lower the alignment does not change the declaration. *)
Goal decls "s_same()" = decls "s_plain()" /\ decls "s_more()" = decls "s_plain()".
Proof. vm_compute. auto. Qed.
