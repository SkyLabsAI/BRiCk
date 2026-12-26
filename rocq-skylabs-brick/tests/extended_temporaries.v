(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Temporaries that a declaration keeps alive

A temporary that is bound to a reference can live longer than its
full-expression (<https://eel.is/c++draft/class.temporary#6>). cpp2v prints it
as [Eextended_temp e vc owner], at its place in the initializer. The examples
have one function for each place, and one for each owner. *)

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu -w" prog cpp:{{
struct T { int x; };
struct D : T {};
struct W { const int &r; };
struct Dflt { const int &r = 5; };
struct NestedDflt { Dflt d{}; };
struct SharedDflt { Dflt d{}; };
struct ArgDflt { Dflt d{}; };
struct Arg { const ArgDflt &a; int b; };
int use(const ArgDflt &);
struct NewDflt { Dflt d{}; };
struct New { const NewDflt &a; const NewDflt *b; };
struct CommaDflt { Dflt d{}; };
T make();

void direct() { const int &r = 1; }
void direct_rvalue() { int &&r = 1; }
void member() { const int &r = make().x; }
void base(D (&mk)()) { const T &r = mk(); }
void conditional(bool b) { const int &r = b ? make().x : make().x; }
void comma() { const int &r = (0, make().x); }
void aggregate() { W w{1}; }
void nested() { const W &w = {1}; }
void default_member() { Dflt d{}; }
void array() { const int (&a)[2] = {1, 2}; }
void binding() { auto &&[x] = make(); }
void condition() { if (const int &r = 1) {} }
void static_storage() { static const int &r = 1; }
void thread_storage() { thread_local const int &r = 1; }
void member_owner() { static NestedDflt d{}; }
void shared_first() { static const SharedDflt &r = SharedDflt{}; }
void shared_new() { new SharedDflt{}; }
void shared_last() { const SharedDflt &r = SharedDflt{}; }
void two_uses_argument() { static Arg t{ArgDflt{}, use(ArgDflt{})}; }
void two_uses_new() { static New t{NewDflt{}, new NewDflt{} }; }
void two_uses_comma() { static const CommaDflt &r = (CommaDflt{}, CommaDflt{}); }
void not_extended() { make().x; }
const int &global = 1;
thread_local const int &thread_global = 1;
}}.

(** ** The printed initializers *)

Fixpoint inits_of (s : Stmt) : list Expr :=
  match s with
  | Sseq ss => flat_map inits_of ss
  | Sexpr e => [e]
  | Sif _ (Some (Dvar _ _ (Some e))) _ _ _ => [e]
  | Sdecl ds =>
      flat_map (fun d =>
        match d with
        | Ddecompose e _ _ | Dvar _ _ (Some e) | Dinit _ _ _ (Some e) => [e]
        | _ => []
        end) ds
  | _ => []
  end.

Definition inits_in (tu : translation_unit) (n : name) : list Expr :=
  match tu.(symbols) !! n with
  | Some (Ofunction f) => if f.(f_body) is Some (Impl s) then inits_of s else []
  | Some (Ovar _ (global_init.Init e)) => [e]
  | _ => []
  end.

Definition inits : name -> list Expr := inits_in source.

(** <<1>> as a temporary of type <<const int>>, and <<make()>>. *)
Definition lit (n : Z) : Expr := Ecast (Cnoop (Tconst Tint)) (Eint n Tint).
Definition make : Expr :=
  Ecall (Ecast Cfun2ptr (Eglobal "make()"%cpp_name (Tfunction type CC_C Ar_Definite "T"%cpp_type []))) [].
(** The member <<x>> of a temporary <<make()>>. *)
Definition make_x : Expr :=
  Emember false (Eextended_temp make Xvalue temp_owner.Automatic) (Field (field_name.Id "x"%pstring) false Tint).

Goal inits "direct()"%cpp_name =
  [Eandclean (Eextended_temp (lit 1) Lvalue temp_owner.Automatic)].
Proof. vm_compute. reflexivity. Qed.

Goal inits "direct_rvalue()"%cpp_name =
  [Eandclean (Eextended_temp (Eint 1 Tint) Xvalue temp_owner.Automatic)].
Proof. vm_compute. reflexivity. Qed.

(** The temporary is the complete object, not the part that the reference
    names. *)
Goal inits "member()"%cpp_name =
  [Eandclean (Ecast (Cnoop (Trv_ref (Tconst Tint))) make_x)].
Proof. vm_compute. reflexivity. Qed.

Goal if inits "base(D (&)())"%cpp_name is
       [Eandclean (Ecast (Cderived2base [] (Tref (Tqualified QC (Tnamed _))))
                     (Eextended_temp _ Lvalue temp_owner.Automatic))]
     then True else False.
Proof. vm_compute. exact I. Qed.

(** The condition selects the temporary at run time. *)
Goal inits "conditional(bool)"%cpp_name =
  [Eandclean (Ecast (Cnoop (Trv_ref (Tconst Tint)))
     (Eif (Ecast Cl2r (Evar "b"%pstring Tbool)) make_x make_x (Trv_ref Tint)))].
Proof. vm_compute. reflexivity. Qed.

Goal inits "comma()"%cpp_name =
  [Eandclean (Ecast (Cnoop (Trv_ref (Tconst Tint))) (Ecomma (Eint 0 Tint) make_x))].
Proof. vm_compute. reflexivity. Qed.

Goal inits "aggregate()"%cpp_name =
  [Eandclean (Einitlist [Eextended_temp (lit 1) Lvalue temp_owner.Automatic] None "W"%cpp_type)].
Proof. vm_compute. reflexivity. Qed.

(** Two temporaries: the class object, and the object of its member. *)
Goal inits "nested()"%cpp_name =
  [Eandclean
     (Eextended_temp
        (Einitlist [Eextended_temp (lit 1) Lvalue temp_owner.Automatic] None (Tconst "W"%cpp_type))
        Lvalue temp_owner.Automatic)].
Proof. vm_compute. reflexivity. Qed.

Goal inits "default_member()"%cpp_name =
  [Einitlist [Edefault_init (Eandclean (Eextended_temp (lit 5) Lvalue temp_owner.Automatic))]
     None "Dflt"%cpp_type].
Proof. vm_compute. reflexivity. Qed.

Goal inits "array()"%cpp_name =
  [Eandclean
     (Eextended_temp (Einitlist [Eint 1 Tint; Eint 2 Tint] None (Tarray (Tconst Tint) 2))
        Lvalue temp_owner.Automatic)].
Proof. vm_compute. reflexivity. Qed.

Goal inits "binding()"%cpp_name = [Eandclean (Eextended_temp make Xvalue temp_owner.Automatic)].
Proof. vm_compute. reflexivity. Qed.

Goal inits "condition()"%cpp_name = inits "direct()"%cpp_name.
Proof. vm_compute. reflexivity. Qed.

(** ** The owners *)

Goal inits "static_storage()"%cpp_name =
  [Eandclean (Eextended_temp (lit 1) Lvalue temp_owner.Static)].
Proof. vm_compute. reflexivity. Qed.

Goal inits "global"%cpp_name = inits "static_storage()"%cpp_name.
Proof. vm_compute. reflexivity. Qed.

Goal inits "thread_storage()"%cpp_name =
  [Eandclean (Eextended_temp (lit 1) Lvalue temp_owner.Thread)].
Proof. vm_compute. reflexivity. Qed.

Goal inits "thread_global"%cpp_name = inits "thread_storage()"%cpp_name.
Proof. vm_compute. reflexivity. Qed.

(** Clang records the member <<NestedDflt::d>>, with automatic storage
    duration, although the object is static. *)
Goal inits "member_owner()"%cpp_name =
  [Einitlist
     [Edefault_init
        (Einitlist [Edefault_init (Eandclean (Eextended_temp (lit 5) Lvalue temp_owner.Member))]
           None "Dflt"%cpp_type)]
     None "NestedDflt"%cpp_type].
Proof. vm_compute. reflexivity. Qed.

(** The three uses of [SharedDflt{}] share the nodes of the default member
    initializer, and Clang records the variable of the last use. The other uses
    do not get the owner of that variable. *)
Definition shared_init (outer inner : temp_owner) : list Expr :=
  let ty := "SharedDflt"%cpp_type in
  [Eandclean
     (Eextended_temp
        (Ecast (Cnoop (Tconst ty))
           (Eexplicit_cast cast_style.functional ty
              (Ecast (Cnoop ty)
                 (Einitlist
                    [Edefault_init
                       (Einitlist [Edefault_init (Eandclean (Eextended_temp (lit 5) Lvalue inner))]
                          None "Dflt"%cpp_type)]
                    None ty))))
        Lvalue outer)].

Goal inits "shared_first()"%cpp_name = shared_init temp_owner.Static temp_owner.Member.
Proof. vm_compute. reflexivity. Qed.

Goal inits "shared_last()"%cpp_name = shared_init temp_owner.Automatic temp_owner.Automatic.
Proof. vm_compute. reflexivity. Qed.

Goal if inits "shared_new()"%cpp_name is
       [Enew _ _ _ _ _
          (Some (Einitlist
             [Edefault_init
                (Einitlist [Edefault_init (Eandclean (Eextended_temp _ _ temp_owner.Member))] _ _)]
             _ _)) _]
     then True else False.
Proof. vm_compute. exact I. Qed.

(** The owners in [e], from left to right, an outer temporary before those in
    it. Only for the shapes below. *)
Fixpoint owners (e : Expr) : list temp_owner :=
  match e with
  | Eextended_temp e _ o => o :: owners e
  | Ematerialize_temp e _ | Eandclean e | Edefault_init e | Ecast _ e | Eexplicit_cast _ _ e =>
      owners e
  | Enew _ _ _ _ _ (Some e) _ => owners e
  | Ecomma e1 e2 => owners e1 ++ owners e2
  | Einitlist es _ _ | Ecall _ es => flat_map owners es
  | _ => []
  end.

(** One initializer uses the nodes of a default member initializer two times,
    and the variable keeps only one of the two objects alive: not the argument
    of the call, the object of the <<new>>, or the left operand of the comma. *)
Goal owners <$> inits "two_uses_argument()"%cpp_name =
  [[temp_owner.Static; temp_owner.Static; temp_owner.Member]].
Proof. vm_compute. reflexivity. Qed.

Goal owners <$> inits "two_uses_new()"%cpp_name =
  [[temp_owner.Static; temp_owner.Static; temp_owner.Member]].
Proof. vm_compute. reflexivity. Qed.

Goal owners <$> inits "two_uses_comma()"%cpp_name =
  [[temp_owner.Static; temp_owner.Member; temp_owner.Static]].
Proof. vm_compute. reflexivity. Qed.

(** A temporary that no declaration keeps alive does not change. *)
Goal inits "not_extended()"%cpp_name =
  [Eandclean (Emember false (Ematerialize_temp make Xvalue) (Field (field_name.Id "x"%pstring) false Tint))].
Proof. vm_compute. reflexivity. Qed.

(** ** The functions on expressions *)

Goal decltype.check_tu source = trace.Success tt.
Proof. vm_compute. reflexivity. Qed.

(** The type is that of [Ematerialize_temp]. *)
Goal forall e vc o,
  decltype_of_expr (Eextended_temp e vc o) = decltype_of_expr (Ematerialize_temp e vc).
Proof. reflexivity. Qed.

(** The comparison sees the owner, and the two kinds of temporaries. *)
Goal bool_decide
       (Eextended_temp (lit 1) Lvalue temp_owner.Automatic =
        Eextended_temp (lit 1) Lvalue temp_owner.Static) = false.
Proof. vm_compute. reflexivity. Qed.

Goal bool_decide
       (Eextended_temp (lit 1) Lvalue temp_owner.Automatic =
        Ematerialize_temp (lit 1) Lvalue) = false.
Proof. vm_compute. reflexivity. Qed.

Goal bool_decide
       (Eextended_temp (lit 1) Lvalue temp_owner.Member =
        Eextended_temp (lit 1) Lvalue temp_owner.Member) = true.
Proof. vm_compute. reflexivity. Qed.

(** The logic has no rule for the node, so it is reported as unsupported. *)
Definition check (n : name) : supported.check.M :=
  from_option supported.check.obj_value ["missing symbol"%pstring] (source.(symbols) !! n).

Goal check "direct()"%cpp_name = ["lifetime-extended temporary"%pstring].
Proof. vm_compute. reflexivity. Qed.

Goal check "not_extended()"%cpp_name = [].
Proof. vm_compute. reflexivity. Qed.

(** ** Typedefs with another alignment

As for the other temporaries (see <<over_aligned_temporaries.v>>), a no-op cast
asks for a proof of a raised alignment, and a temporary that can have less than
the natural alignment is unsupported. *)

#[check_types]
cpp.prog realigned flags "-std=c++20 --target=x86_64-linux-gnu -w" prog cpp:{{
typedef int I64 __attribute__((aligned(64)));
typedef int I1 __attribute__((aligned(1)));
struct S { int x; };
typedef S O __attribute__((aligned(64)));
typedef int Row[16] __attribute__((aligned(64)));
struct R64 { const I64 &r; };
struct Dflt64 { const I64 &r = 5; };
struct DfltO { const O &r = O{1}; };
struct DfltLow { const I1 &r = 5; };
I64 make_int();
I1 make_low();

void literal() { const I64 &r = 5; }
void rvalue() { I64 &&r = 5; }
void call() { const I64 &r = make_int(); }
void object() { const O &r = O{1}; }
void object_natural() { const O &r = S{1}; }
void static_storage() { static const I64 &r = 5; }
void aggregate() { R64 w{5}; }
void default_member() { Dflt64 d{}; }
void default_object() { DfltO d{}; }
void binding() { auto &&[x] = O{1}; }
const I64 &global = 5;
void natural_ref() { const int &r = make_int(); }

void low() { const I1 &r = 5; }
void low_cast() { const int &r = (int)make_low(); }
void low_default() { DfltLow d{}; }
void raised_elements() { int (&&r)[1][16] = (Row[1]){}; }

void default_arg(const O & = O{1});
void not_extended() { default_arg(); }
}}.

(** What an initializer binds: the type of the no-op cast that is nearest to the
    temporary, if any, and the owner of the temporary, if any. *)
Inductive bound :=
| Temp (check : option type) (owner : option temp_owner)
| Unsupported (msg : PrimString.string)
| Other.

Fixpoint bound_of (e : Expr) : bound :=
  match e with
  | Eandclean e | Edefault_init e | Eimplicit e | Einitlist [e] _ _ | Ecall _ [e] => bound_of e
  | Ecast (Cnoop ty) e =>
      match bound_of e with
      | Temp None o => Temp (Some ty) o
      | b => b
      end
  | Eextended_temp _ _ o => Temp None (Some o)
  | Ematerialize_temp _ _ => Temp None None
  | Eunsupported msg _ => Unsupported msg
  | _ => Other
  end.

Definition bounds (n : name) : list bound := bound_of <$> inits_in realigned n.

(** The check of the alignment 64 for a reference to a constant [ty]. *)
Definition check64 (ty : type) : option type := Some (Tref (Tconst (Trealigned 64 ty))).
Definition automatic64 (ty : type) : list bound := [Temp (check64 ty) (Some temp_owner.Automatic)].

Goal bounds "literal()"%cpp_name = automatic64 Tint.
Proof. vm_compute. reflexivity. Qed.
Goal bounds "rvalue()"%cpp_name =
  [Temp (Some (Trv_ref (Trealigned 64 Tint))) (Some temp_owner.Automatic)].
Proof. vm_compute. reflexivity. Qed.
Goal bounds "call()"%cpp_name = automatic64 Tint.
Proof. vm_compute. reflexivity. Qed.
Goal bounds "object()"%cpp_name = automatic64 "S"%cpp_type.
Proof. vm_compute. reflexivity. Qed.
Goal bounds "object_natural()"%cpp_name = automatic64 "S"%cpp_type.
Proof. vm_compute. reflexivity. Qed.
Goal bounds "static_storage()"%cpp_name = [Temp (check64 Tint) (Some temp_owner.Static)].
Proof. vm_compute. reflexivity. Qed.
Goal bounds "global"%cpp_name = bounds "static_storage()"%cpp_name.
Proof. vm_compute. reflexivity. Qed.
Goal bounds "aggregate()"%cpp_name = automatic64 Tint.
Proof. vm_compute. reflexivity. Qed.
Goal bounds "default_member()"%cpp_name = automatic64 Tint.
Proof. vm_compute. reflexivity. Qed.
Goal bounds "default_object()"%cpp_name = automatic64 "S"%cpp_type.
Proof. vm_compute. reflexivity. Qed.
Goal bounds "binding()"%cpp_name =
  [Temp (Some (Trv_ref (Trealigned 64 "S"%cpp_type))) (Some temp_owner.Automatic)].
Proof. vm_compute. reflexivity. Qed.

(** A reference with the natural alignment needs no proof of a higher one. *)
Goal bounds "natural_ref()"%cpp_name =
  [Temp (Some (Tref (Tconst Tint))) (Some temp_owner.Automatic)].
Proof. vm_compute. reflexivity. Qed.

Goal Forall (fun n => bounds n = [Unsupported "MaterializeTemporaryExpr"%pstring])
  ["low()"%cpp_name; "low_cast()"%cpp_name; "low_default()"%cpp_name; "raised_elements()"%cpp_name].
Proof. repeat constructor; vm_compute; reflexivity. Qed.

(** The same for a temporary of a default argument, which nothing extends. *)
Goal bounds "not_extended()"%cpp_name = [Temp (check64 "S"%cpp_type) None].
Proof. vm_compute. reflexivity. Qed.
