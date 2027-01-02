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

If the types of the arms of a conditional expression differ only in typedefs, GCC
gives it the type of its second operand, and Clang a common type. In [l_cond]
below, the elements of [a] have the typedef [I1], with the alignment 1. The type of
the initializer is [int[2]] in Clang. GCC allocates the object at the alignment 1.
GCC also ignores the cast in [l_reinterpret]. In [l_redecl], it uses the typedef that
only the friend declaration has, and in [l_member], that of the definition of the
template. Thus cpp2v refuses a copy of an array if the
initializer uses an array type with a lower alignment anywhere. In [l_raised], GCC
ignores the typedef that raises the alignment to 8.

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
typedef int I1 LOW;
typedef int J1 LOW;
typedef Pair Pair1 LOW;
typedef Pair Pair8 __attribute__((aligned(8)));
typedef int Row8[2] __attribute__((aligned(8)));
typedef Row8 Rows4[1] __attribute__((aligned(4)));
int (&row())[2];
struct Friend { friend I1 (&row())[2]; };
template <class T> struct Rows { int (&row())[2]; T (&col())[2]; };
template <class T> I1 (&Rows<T>::row())[2] { return ::row(); }
template <class T> T (&Rows<T>::col())[2] { return ::row(); }
template <class T> constexpr bool is_int = false;
template <> constexpr bool is_int<int> = true;
template <class T> constexpr int zero = 0;
extern int low[2] LOW;
Pair make();
Pair1 make1();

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
int l_typedef() { auto [x, y] = make1(); return 0; }
// The type of the elements has the alignment 8.
int l_array8(Pair8 (&a)[2]) { __attribute__((aligned(4))) auto [x, y] = a; return 0; }

int l_rows(Rows4 &a) { auto [x] = a; return 0; }
// GCC ignores the typedef in [l_raised], but not in [l_rows8].
int l_raised(Pair8 &p) { auto [x, y] = p; return 0; }
int l_rows8(Row8 (&a)[1]) { auto [x] = a; return 0; }
// A conditional expression with an arm that has a lower alignment.
// The parameters are pointers: cpp2v refuses a parameter [I1 (&)[2] ].
int l_cond(bool c, I1 (*a)[2], int (&b)[2]) { auto [x, y] = c ? *a : b; return x; }
int l_cond_ptr(bool c, I1 (*a)[2], int (*b)[2]) { auto [x, y] = *(c ? a : b); return x; }
int l_cond_two(bool c, I1 (*a)[2], J1 (*b)[2]) { auto [x, y] = c ? *a : *b; return x; }
// Clang converts the arm to the common type, [int (*const *)[2]].
int l_cond_quals(bool c, I1 (**a)[2], int (*const *b)[2]) {
  auto [x, y] = **(c ? a : b); return x;
}
int l_reinterpret(I1 (*a)[2]) { auto [x, y] = *reinterpret_cast<int (*)[2]>(a); return x; }
int l_redecl() { auto [x, y] = row(); return x; }
int l_member(Rows<int> &r) { auto [x, y] = r.row(); return x; }
// The attribute is one of [q] in Clang, and one of the array type in GCC.
int l_declarator(int (&a)[2]) { int (LOW &q)[2] = a; auto [x, y] = q; return x; }
// Here, the object has the alignment 4 in GCC too.
int l_attribute() { auto [x, y] = low; return x; }
int l_static_cast(I1 (*a)[2]) { auto [x, y] = static_cast<int (&)[2]>(*a); return x; }

// At least the alignment of the type: supported.
int s_plain() { auto [x, y] = Pair{1, 2}; return x; }
int s_same() { __attribute__((aligned(4))) auto [x, y] = Pair{1, 2}; return x; }
int s_more() { __attribute__((aligned(64))) auto [x, y] = Pair{1, 2}; return x; }
int s_array(int (&a)[2]) { auto [x, y] = a; return x; }
// The declaration allocates no object of type [Pair].
int s_ref(Pair &p) { LOW auto &[x, y] = p; return x; }
// The type of the elements has the alignment 1 in BRiCk too, [Trealigned 1 Tint].
int s_array1(I1 (*a)[2]) { auto [x, y] = *a; return x; }
int s_cond(bool c, int (&a)[2], int (&b)[2]) { auto [x, y] = c ? a : b; return x; }
int s_cond1(bool c, I1 (*a)[2], I1 (*b)[2]) { auto [x, y] = c ? *a : *b; return x; }
// An arm with a higher alignment, 8.
int s_cond8(bool c, int (&a)[1][2], Row8 (&b)[1]) { auto [x] = c ? a : b; return 0; }
// The index does not give the array its type.
int s_index(int (&a)[3][2], I1 *i) { auto [x, y] = a[*i]; return x; }
int s_member(Rows<int> &r) { auto [x, y] = r.col(); return x; }
int s_vartemplate(int (&a)[2][2], int (&b)[2]) {
  auto [x, y] = is_int<int> ? a[zero<int>] : b; return x;
}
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
                "l_tuple(Tup&)"; "l_if()"; "l_for()"; "template <class> l_template<Pair>($0) -> int";
                "template <int> l_template_align<1>() -> int"; "l_typedef()";
                "l_array8(Pair(&)[2])"; "l_rows(int(&)[1][2])"; "l_cond(bool, int(*)[2], int(&)[2])";
                "l_cond_ptr(bool, int(*)[2], int(*)[2])";
                "l_cond_two(bool, int(*)[2], int(*)[2])";
                "l_cond_quals(bool, int(**)[2], int(*const*)[2])";
                "l_reinterpret(int(*)[2])"; "l_redecl()"; "l_member(Rows<int>&)";
                "l_declarator(int(&)[2])"; "l_static_cast(int(*)[2])"; "l_attribute()";
                "l_raised(Pair&)"; "l_rows8(int(&)[1][2])"]%cpp_name
     = refused <$> ["Pair"; "Pair"; "const Pair"; "Pair"; "int[2]";
                    "Tup"; "Pair"; "Pair"; "Pair"; "Pair"; Trealigned 1 "Pair";
                    Tarray (Trealigned 8 "Pair") 2;
                    Trealigned 4 (Tarray (Trealigned 8 "int[2]") 1);
                    "int[2]"; "int[2]"; "int[2]"; "int[2]"; "int[2]"; "int[2]"; "int[2]";
                    "int[2]"; "int[2]"; "int[2]"; Trealigned 8 "Pair"; Tarray (Trealigned 8 "int[2]") 1]%cpp_type.
Proof. vm_compute. reflexivity. Qed.

(** At least the alignment of the type: the initializer is printed, with the type of the object. *)
Goal (fun n => decltype_of_expr <$> inits n)
       <$> ["s_plain()"; "s_same()"; "s_more()"; "s_array(int(&)[2])"; "s_ref(Pair&)";
            "s_array1(int(*)[2])"; "s_cond(bool, int(&)[2], int(&)[2])";
            "s_cond1(bool, int(*)[2], int(*)[2])"; "s_throw(bool, int(&)[2])";
            "template <int> l_template_align<8>() -> int";
            "s_cond8(bool, int(&)[1][2], int(&)[1][2])"; "s_index(int(&)[3][2], int*)";
            "s_member(Rows<int>&)"; "s_vartemplate(int(&)[2][2], int(&)[2])"]%cpp_name
     = (fun ty => [ty])
       <$> ["Pair"; "Pair"; "Pair"; "int[2]"; "Pair&"; Tarray (Trealigned 1 "int") 2;
            "int[2]"; Tarray (Trealigned 1 "int") 2; "int[2]"; "Pair";
            "int[1][2]"; "int[2]"; "int[2]"; "int[2]"]%cpp_type.
Proof. vm_compute. reflexivity. Qed.

(** The initializers have no unsupported part. *)
Definition unsupported (n : name) : option bool := has_unsupportedS <$> body_of n.

Goal unsupported <$> ["s_plain()"; "s_same()"; "s_more()"; "s_array(int(&)[2])";
                      "s_ref(Pair&)"; "s_array1(int(*)[2])";
                      "s_cond(bool, int(&)[2], int(&)[2])";
                      "s_cond1(bool, int(*)[2], int(*)[2])"; "template <int> l_template_align<8>() -> int";
                      "s_cond8(bool, int(&)[1][2], int(&)[1][2])"; "s_index(int(&)[3][2], int*)";
                      "s_member(Rows<int>&)"; "s_vartemplate(int(&)[2][2], int(&)[2])"]%cpp_name
     = replicate 13 (Some false).
Proof. vm_compute. reflexivity. Qed.

(** The check for unsupported parts finds the refused declarations. *)
Goal unsupported <$> ["l_value()"; "l_array(int(&)[2])"; "l_if()"; "l_for()"]%cpp_name
     = replicate 4 (Some true).
Proof. vm_compute. reflexivity. Qed.

(** An attribute that does not lower the alignment does not change the declaration. *)
Goal decls "s_same()" = decls "s_plain()" /\ decls "s_more()" = decls "s_plain()".
Proof. vm_compute. auto. Qed.
