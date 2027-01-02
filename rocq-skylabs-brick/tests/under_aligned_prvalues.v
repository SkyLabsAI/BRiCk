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

(** * Prvalues of typedefs that lower the alignment

The type [S] needs 32-byte alignment, and its typedef [U] lowers that to 1 byte.
A prvalue of type <<U>> can initialize an object that the program has, such as a
variable of type <<S>>. The object then has the alignment of its own type, and
cpp2v prints the prvalue. Elsewhere, the compiler makes an object at the
alignment of <<U>>, and cpp2v refuses the prvalue. The operand of <<sizeof>> is
not evaluated, so it needs no object. *)

#[check_types]
cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu -w" prog cpp:{{
struct alignas(32) S { char x; S(char); S(const S &); ~S(); };
typedef S U __attribute__((aligned(1)));
struct Q { int a; };
typedef Q UQ __attribute__((aligned(1)));

U make();
void byS(S);
void lowS(const S &);

void variable() { S s = U{'a'}; }
void variable_call() { S s = make(); }
void variable_cond(bool b) { S s = b ? U{'a'} : S{'b'}; }
void variable_comma() { S s = (0, U{'a'}); }
void element() { S s[1] = {U{'a'} }; }
struct Agg { S s; };
void member() { Agg a{U{'a'} }; }
union Union { Q q; int i; };
void union_member() { Union u{UQ{1} }; }
struct Default { Q q = UQ{1}; };
void default_member() { Default d{}; }
struct Mem { Q q; Mem(); };
Mem::Mem() : q(UQ{1}) {}
S result() { return U{'a'}; }
void allocated() { new Q(UQ{1}); }
unsigned long not_evaluated() { return sizeof(U{'a'}); }

void discarded() { U{'a'}; }
void argument() { byS(U{'a'}); }
void temporary() { lowS(U{'a'}); }
struct Overlap { [[no_unique_address]] S s; };
void overlapping_member() { Overlap o{make()}; }
struct Derived : S {};
void base() { Derived d{make()}; }
void structured_binding() { auto [a] = static_cast<Q>(UQ{1}); }
U under_aligned_result() { return U{'a'}; }
void under_aligned_allocated() { new UQ{1}; }
void discarded_operand() { S s = (U{'a'}, S{'b'}); }
}}.

(** The initializer, the result or the expression in a function. *)
Definition expr (n : name) : option Expr :=
  if source.(symbols) !! n is Some (Ofunction f) then
    match f.(f_body) with
    | Some (Impl (Sseq [Sdecl [Dvar _ _ (Some e)]]))
    | Some (Impl (Sseq [Sdecl [Ddecompose e _ _]]))
    | Some (Impl (Sseq [Sreturn (Some e)]))
    | Some (Impl (Sseq [Sexpr e])) => Some (if e is Eandclean e then e else e)
    | _ => None
    end
  else None.

Abbreviation S := (Tnamed (Nglobal (Nid "S"%pstring))).
Abbreviation Q := (Tnamed (Nglobal (Nid "Q"%pstring))).

Definition ctor (c : N) : Expr := Econstructor "S::S(char)"%cpp_name [Echar c Tchar] S.
Definition aggr : Expr :=
  Eexplicit_cast cast_style.functional Q (Ecast (Cnoop Q) (Einitlist [Eint 1 Tint] None Q)).

(** ** The program has the object *)

Goal expr "variable()"%cpp_name = Some (ctor 97).
Proof. vm_compute. reflexivity. Qed.
Goal expr "variable_call()"%cpp_name =
  Some (Ecall (Ecast Cfun2ptr (Eglobal "make()"%cpp_name (Tfunction type CC_C Ar_Definite S []))) []).
Proof. vm_compute. reflexivity. Qed.
Goal expr "variable_cond(bool)"%cpp_name =
  Some (Eif (Ecast Cl2r (Evar "b"%pstring Tbool)) (ctor 97) (ctor 98) S).
Proof. vm_compute. reflexivity. Qed.
Goal expr "variable_comma()"%cpp_name = Some (Ecomma (Eint 0 Tint) (ctor 97)).
Proof. vm_compute. reflexivity. Qed.
Goal expr "element()"%cpp_name = Some (Einitlist [ctor 97] None (Tarray S 1)).
Proof. vm_compute. reflexivity. Qed.
Goal expr "member()"%cpp_name = Some (Einitlist [ctor 97] None "Agg"%cpp_type).
Proof. vm_compute. reflexivity. Qed.
Goal expr "union_member()"%cpp_name =
  Some (Einitlist_union (Nid "q"%pstring) (Some aggr) "Union"%cpp_type).
Proof. vm_compute. reflexivity. Qed.
Goal expr "default_member()"%cpp_name = Some (Einitlist [aggr] None "Default"%cpp_type).
Proof. vm_compute. reflexivity. Qed.
Goal if source.(symbols) !! "Mem::Mem()"%cpp_name is Some (Oconstructor c) then
       if c.(c_body) is Some (UserDefined ([i], _)) then i.(init_init) = aggr else False
     else False.
Proof. vm_compute. reflexivity. Qed.
Goal expr "result()"%cpp_name = Some (ctor 97).
Proof. vm_compute. reflexivity. Qed.
Goal if expr "allocated()"%cpp_name is Some (Enew _ _ _ t None (Some e) _) then (t, e) = (Q, aggr)
     else False.
Proof. vm_compute. reflexivity. Qed.

(** The operand of [sizeof] needs no object. *)
Goal expr "not_evaluated()"%cpp_name = Some (Esizeof (inr (ctor 97)) Tulong).
Proof. vm_compute. reflexivity. Qed.

(** ** The compiler makes the object, or it has less than the natural alignment

GCC initializes a [[no_unique_address]] member and a base class with a copy of an
object that it makes. An attribute can lower the alignment of the object of a
structured binding, and cpp2v does not print that alignment. *)

Fixpoint refused (e : Expr) : bool :=
  match e with
  | Eunsupported _ _ => true
  | Ecall _ es => existsb refused es
  | Ecomma e1 e2 => refused e1 || refused e2
  | Ecast _ e | Eexplicit_cast _ _ e | Eoverlapping_init e => refused e
  | Enew _ _ _ _ _ (Some e) _ => refused e
  | Einitlist es _ _ | Econstructor _ es _ => existsb refused es
  | _ => false
  end.
Goal map (option_map refused ∘ expr)
  ["discarded()"; "argument()"; "temporary()"; "under_aligned_result()";
   "under_aligned_allocated()"; "discarded_operand()"; "overlapping_member()"; "base()";
   "structured_binding()"; "variable()"; "result()"]%cpp_name =
  replicate 9 (Some true) ++ replicate 2 (Some false).
Proof. vm_compute. reflexivity. Qed.
