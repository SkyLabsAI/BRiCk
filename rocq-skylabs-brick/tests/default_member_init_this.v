Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** In an aggregate initialization, <<this>> in a default member initializer
    is the object in initialization
    (<https://eel.is/c++draft/expr.prim.this#1>,
    <https://eel.is/c++draft/dcl.init.aggr#6.1>). cpp2v prints such an element
    as [Edefault_init], and [elem_init] gives it the <<this>> of that object.
    An explicit element, and the member initializer of a constructor, keep the
    <<this>> of the function. *)
#[check_types]
cpp.prog source flags "-std=c++17" prog cpp:{{
  struct Agg {
    int a;
    int b = a;
    int f() { Agg x{7}; return x.b; }
    int g() { Agg x{7, a}; return x.b; }
  };
  int free_function() { Agg x{7}; return x.b; }

  struct Ctor {
    int a;
    int b = a;
    Ctor(int a) : a(a) {}
    Ctor() : a(1) { Agg x{7}; b = x.b; }
  };

  struct Plain { int a; int b = 5; };
  int plain() { Plain p{1}; return p.b; }

  union Un { int i; const void *self = this; };
  void union_member() { Un u{}; }

  template <class T> struct Tmpl { T a; T b = a; };
  int instance() { Tmpl<int> x{7}; return x.b; }
}}.

(** The shape of an initializer. *)
Fixpoint shape (e : Expr) : PrimString.string :=
  match e with
  | Edefault_init e => PrimString.cat "default: " (shape e)
  | Ecast (Cbitcast _) (Ethis _) => "this"
  | Eint _ _ => "literal"
  | Ecast Cl2r (Emember true (Ethis _) _ _ _) => "this->member"
  | Ecast Cl2r (Evar _ _) => "variable"
  | _ => "other"
  end.

(** The initializer list of the variable that the body [s] declares first. *)
Definition first_initlist (s : Stmt) : option (list PrimString.string) :=
  match s with
  | Sseq (Sdecl (Dvar _ _ (Some (Einitlist es _ _)) :: _) :: _) => Some (shape <$> es)
  | _ => None
  end.

Definition body_in (tu : translation_unit) (f : name) : option Stmt :=
  match tu.(symbols) !! f with
  | Some (Omethod m) =>
      match m.(m_body) with Some (UserDefined s) => Some s | _ => None end
  | Some (Ofunction f) =>
      match f.(f_body) with Some (Impl s) => Some s | _ => None end
  | Some (Oconstructor c) =>
      match c.(c_body) with Some (UserDefined (_, s)) => Some s | _ => None end
  | _ => None
  end.

Definition body : name -> option Stmt := body_in source.

Definition member_inits (f : name) : option (list PrimString.string) :=
  match source.(symbols) !! f with
  | Some (Oconstructor c) =>
      match c.(c_body) with
      | Some (UserDefined (inits, _)) => Some ((fun i => shape i.(init_init)) <$> inits)
      | _ => None
      end
  | _ => None
  end.

(** Aggregate initializations in a member function, in a function and in the
    body of a constructor. *)
Goal body "Agg::f()" ≫= first_initlist = Some ["literal"; "default: this->member"]%pstring.
Proof. by vm_compute. Qed.

Goal body "free_function()" ≫= first_initlist = Some ["literal"; "default: this->member"]%pstring.
Proof. by vm_compute. Qed.

Goal body "Ctor::Ctor()" ≫= first_initlist = Some ["literal"; "default: this->member"]%pstring.
Proof. by vm_compute. Qed.

(** An explicit element keeps the <<this>> of the enclosing function. *)
Goal body "Agg::g()" ≫= first_initlist = Some ["literal"; "this->member"]%pstring.
Proof. by vm_compute. Qed.

(** The member initializers of a constructor keep the default member
    initializer of [b]. *)
Goal member_inits "Ctor::Ctor(int)" = Some ["variable"; "this->member"]%pstring.
Proof. by vm_compute. Qed.

Goal member_inits "Ctor::Ctor()" = Some ["literal"; "this->member"]%pstring.
Proof. by vm_compute. Qed.

(** A default member initializer without <<this>> has the node too. *)
Goal body "plain()" ≫= first_initlist = Some ["literal"; "default: literal"]%pstring.
Proof. by vm_compute. Qed.

Goal body "instance()" ≫= first_initlist = Some ["literal"; "default: this->member"]%pstring.
Proof. by vm_compute. Qed.

(** The initializer of the active member of a union. *)
Goal if body "union_member()" is
       Some (Sseq [Sdecl [Dvar _ _ (Some (Einitlist_union _ (Some e) _))]])
     then shape e = "default: this"%pstring else False.
Proof. by vm_compute. Qed.

(** In an anonymous union, <<this>> is the union. The list of the union has the
    node, not the list of the object that contains it. This program has no
    [#[check_types]]: the type checker refuses the implicit constructor of
    [Anon], where Clang gives <<this>> the type of the union. *)
cpp.prog anonymous flags "-std=c++17" prog cpp:{{
  struct Anon { int k; union { const void *self = this; int i; }; };
  void f() { Anon x{1}; }
}}.
Goal if body_in anonymous "f()" is
       Some (Sseq [Sdecl [Dvar _ _ (Some (Einitlist [_; Einitlist_union _ (Some e) _] _ _))]])
     then shape e = "default: this"%pstring else False.
Proof. by vm_compute. Qed.

(** ** The region of an element *)

Goal forall ρ this e, elem_init ρ this (Edefault_init e) = (Remp this None Tvoid, e).
Proof. done. Qed.

Goal forall p, default_init_this "Agg" p = Some p.
Proof. done. Qed.

(** There is no <<this>> in an anonymous struct or union, because GCC uses the
    address of another object. The names are those that cpp2v prints:
    [Outer::@5] is an anonymous struct without a named field. *)
cpp.prog no_this flags "-std=c++17" prog cpp:{{
  struct Outer {
    int k;
    struct { int a; int b = a; };
    union { const void *self = this; int i; };
    struct { int c; int d = c; } named;
    struct { struct { int e; int f; }; };
  };
  void f() { Outer x{1}; }
}}.
(** The classes and unions of the program, and whether they have a <<this>>. *)
Goal ((fun x => (x.1, if default_init_this x.1 nullptr is Some _ then true else false)) <$>
    List.filter (fun x => match x.2 with Gstruct _ | Gunion _ => true | _ => false end)
      (NM.elements no_this.(types))) =
  [("Outer", true); ("Outer::@5", false); ("Outer::@named", true); ("Outer::.a", false);
   ("Outer::@5::.e", false); ("Outer::.self", false)]%cpp_name.
Proof. by vm_compute. Qed.

Goal forall ρ this t, elem_init ρ this (Ethis t) = (ρ, Ethis t).
Proof. done. Qed.

(** ** The type checker

    It gives [Ethis] in the node the type of the class that the list
    initializes, and refuses the node in all other places. *)
Definition accepts (e : Expr) : bool :=
  if trace.runO (typed.decltype.of_expr source e) then true else false.
Definition this_of (cls : name) : Expr :=
  Emember true (Ethis (Tptr (Tnamed cls))) (Nid "a") false Tint.

Goal accepts (Einitlist [Eint 7 Tint; Edefault_init (Ecast Cl2r (this_of "Agg"))] None "Agg"%cpp_type) = true.
Proof. by vm_compute. Qed.
Goal accepts (Einitlist [Eint 7 Tint; Edefault_init (Ecast Cl2r (this_of "Ctor"))] None "Agg"%cpp_type) = false.
Proof. by vm_compute. Qed.
Goal accepts (Einitlist [Eint 7 Tint; Ecast Cl2r (this_of "Agg")] None "Agg"%cpp_type) = false.
Proof. by vm_compute. Qed.
Goal accepts (Edefault_init (Eint 5 Tint)) = false.
Proof. by vm_compute. Qed.
