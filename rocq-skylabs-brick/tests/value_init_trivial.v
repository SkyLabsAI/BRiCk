(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** Value initialization <<T()>> of an aggregate class whose default
    constructor is trivial.

    C++ zero-initializes the object and then default-initializes it
    (<https://eel.is/c++draft/dcl.init.general#8.1>). The trivial default
    constructor does nothing, so cpp2v prints the zero-initialization
    (<https://eel.is/c++draft/dcl.init.general#5>) with the nodes of an
    aggregate initialization, and not a call of the constructor, which would
    leave the members without a value.

    Here we check that
    - <<Z v = Z();>> has the same initializer as <<Z v{};>>, for a class [Z]
      with a scalar member, and gets it also in a new-expression, for an array with
      a bound that is not a constant, in the initializer of a member and of a
      base, and for a temporary;
    - a union gets its first member, with the value zero;
    - the constructor call stays for a class that is not an aggregate, for
      a constructor that is not trivial, and for default-initialization;
    - the rules give the member the value zero ([value_init_zero]). *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

cpp.prog source flags "-std=c++20" prog cpp:{{
struct Z { int x; };
union U { int i; char c; };
struct Nested { Z z; U u; int a[2]; };
class Priv { int hidden; };
enum E { E0, E1 };
struct WithEnum { E e; };
struct Init { int a = 23; int b; };
struct User { int x; User() {} };

int value() { Z v = Z(); return v.x; }
int braces() { Z v{}; return v.x; }
int a_union() { U v = U(); return v.i; }
int nested() { Nested v = Nested(); return v.z.x; }
E an_enum() { WithEnum v = WithEnum(); return v.e; }
int a_new() { Z* v = new Z(); int r = v->x; delete v; return r; }
int temporary() { int v = Z().x; return v; }
struct Holder { Z z; Holder() : z() {} };
struct D : Z { D() : Z() {} };
int new_dynamic(unsigned long n) { Z* v = new Z[n](); delete[] v; return 0; }

int non_aggregate() { Priv v = Priv(); return 0; }
int non_trivial() { Init v = Init(); return v.a + v.b; }
int user_provided() { User v = User(); return 0; }
int default_init() { Z v; v.x = 1; return v.x; }
}}.

(** The initializer of the first variable that the function [f] declares. *)
Definition first_init (f : obj_name) : option Expr :=
  match source.(symbols) !! f with
  | Some (Ofunction {| f_body := Some (Impl (Sseq (Sdecl (Dvar _ _ init :: _) :: _))) |}) => init
  | _ => None
  end.

Definition zero_Z : Expr := Einitlist [Eimplicit_init "int"] None "Z".

Goal first_init "value()" = Some zero_Z.
Proof. by vm_compute. Qed.

Goal first_init "value()" = first_init "braces()".
Proof. by vm_compute. Qed.

Goal first_init "a_union()" = Some (Einitlist_union (Nid "i") (Some (Eimplicit_init "int")) "U").
Proof. by vm_compute. Qed.

Goal first_init "nested()" =
  Some (Einitlist
          [zero_Z;
           Einitlist_union (Nid "i") (Some (Eimplicit_init "int")) "U";
           Eimplicit_init "int[2]"]
          None "Nested").
Proof. by vm_compute. Qed.

Goal match first_init "a_new()" with
     | Some (Enew _ _ _ _ _ init _) => init
     | _ => None
     end = Some zero_Z.
Proof. by vm_compute. Qed.

Goal first_init "temporary()" =
  Some (Eandclean (Ecast Cl2r
          (Emember false (Ematerialize_temp zero_Z Xvalue) (Nid "x") false "int"))).
Proof. by vm_compute. Qed.

Goal match source.(symbols) !! "Holder::Holder()"%cpp_name with
     | Some (Oconstructor {| c_body := Some (UserDefined (inits, _)) |}) => init_init <$> inits
     | _ => []
     end = [zero_Z].
Proof. by vm_compute. Qed.

Goal match source.(symbols) !! "D::D()"%cpp_name with
     | Some (Oconstructor {| c_body := Some (UserDefined (inits, _)) |}) => init_init <$> inits
     | _ => []
     end = [zero_Z].
Proof. by vm_compute. Qed.

Goal match first_init "new_dynamic(unsigned long)" with
     | Some (Enew _ _ _ _ _ init _) => init
     | _ => None
     end = Some (Einitlist [] (Some zero_Z) (Tincomplete_array "Z")).
Proof. by vm_compute. Qed.

(** The constructor call stays. *)
Goal first_init "non_aggregate()" = Some (Econstructor "Priv::Priv()" [] "Priv").
Proof. by vm_compute. Qed.

Goal first_init "non_trivial()" = Some (Econstructor "Init::Init()" [] "Init").
Proof. by vm_compute. Qed.

Goal first_init "user_provided()" = Some (Econstructor "User::User()" [] "User").
Proof. by vm_compute. Qed.

Goal first_init "default_init()" = Some (Econstructor "Z::Z()" [] "Z").
Proof. by vm_compute. Qed.

(** An enumeration has a zero value, by its underlying type. *)
Goal zero_init_val source "enum E" = Some (Vint 0).
Proof. by vm_compute. Qed.

Goal decltype.check_tu source = trace.Success tt.
Proof. by vm_compute. Qed.

(** The rule for the new array of [new_dynamic], for each bound [n]: each
    element is initialized with [zero_Z]. *)
Section new_dynamic.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma value_init_dynamic_array (ρ : region) (p : ptr) (n : N) (Q : FreeTemps -> epred) :
    wp_array_init_fill source ρ "Z" p [] (Some zero_Z) n Q
    |-- wp_init source ρ (Tarray "Z" n) p
          (Einitlist [] (Some zero_Z) (Tincomplete_array "Z")) Q.
  Proof. by apply E.wp_init_initlist_array. Qed.
End new_dynamic.

(** With the rules for an initializer list, the member has the value zero. *)
Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.

  Lemma value_init_zero (ρ : region) (p : ptr) (Q : FreeTemps -> epred) :
    p |-> unsettledR source false "Z" 1$m **
    (p |-> derivationsR source true "Z" ["Z"%cpp_name] 1$m -*
     p ,, _field "Z::x" |-> tptsto_fuzzyR "int" 1$m 0 -*
     p |-> structR "Z" 1$m -* Q (FreeTemps.id >*> FreeTemps.id)%free)
    |-- wp_init source ρ "Z" p zero_Z Q.
  Proof.
    rewrite -E.wp_init_initlist_struct; last done.
    set s := (types source !! "Z"%cpp_name). vm_compute in s. subst s.
    rewrite /wp_struct_initlist /= /wp_init_identity.
    iIntros "[$ HQ] _ D".
    rewrite /qual_norm /=. iApply wp_initialize_unqualified_intro. cbn.
    iApply E.wp_operand_implicit_init; first done.
    iIntros "X S". iApply ("HQ" with "D X S").
  Qed.
End with_cpp.
