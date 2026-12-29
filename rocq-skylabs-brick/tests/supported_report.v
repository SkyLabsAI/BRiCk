(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.bi.errors.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.syntax.supported.

(** * [supported.report]: one case per status and per failure *)

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
struct Bits { int a : 3; };
struct Mixed { int a : 3; int p; };
struct VBase {};
struct Virt : virtual VBase {};
struct HasBits { Bits b; };
struct Node { Node *next; Bits *bits; };
union U { int i; char c; };
struct P { int b; };
union N { P a; int arr[4]; };
struct W { int k; U u; };
struct W2 { int k; N n; };
struct AnonU { union { int x; char y; }; };
struct Anon { union { int x; char y; }; Anon() : x(1) {} };
struct Base { virtual ~Base(); };
struct Derived : Base {};

int by_value(Bits b) { return b.a; }
int by_value_virt(Virt v) { return 0; }
int by_pointer(Bits *b) { return b == nullptr; }
int through_field(HasBits *h) { return h->b.a; }
int linked(Node n) { return n.next == nullptr; }
int static_local() { static int x = 0; return x; }
int calls_static_local() { return static_local(); }
int use_union(U u) { u.c = 1; return u.i; }
int arrow_union(U *u) { u->c = 1; return 0; }
int read_union(U *u) { return u->i; }
int nested_write(N *n, int x) { n->a.b = x; return 0; }
int array_write(N *n, int i) { n->arr[i] = 1; return 0; }
int preinc_union(U *u) { ++u->i; return 0; }
int compound_union(U *u) { u->i += 2; return 0; }
int address_union(U *u) { int *p = &u->i; return p == nullptr; }
int write_through(U *u) { int *p = &u->i; *p = 1; return 0; }
int nested_read(N *n) { return n->a.b + n->arr[0]; }
int member_union_write(W *w) { w->u.c = 1; return 0; }
int member_union_read(W *w) { return w->u.c; }
int struct_member_assign(N *n, P p) { n->a = p; return 0; }
int nested_struct_assign(W2 *w, P p) { w->n.a = p; return 0; }
int explicit_assign(N *n, P p) { n->a.operator=(p); return 0; }
int whole_union_assign(U *u1, U *u2) { *u1 = *u2; return 0; }
int member_union_assign(W *w, U v) { w->u = v; return 0; }
int anon_write(AnonU *a) { a->x = 1; return 0; }
int anon_read(AnonU *a) { return a->x; }
int arrow_bits(Bits *b) { return b->a; }
int plain_member(Mixed *m) { return m->p; }
int take_bits(Bits b) { return b.a; }
void address_only() { auto p = &take_bits; (void)p; }
int call_through(Bits *b) { auto p = &take_bits; return p( *b); }
int read_volatile(volatile int *p) { return *p; }
void volatile_local() { volatile int x = 0; (void)x; }
bool dyn(Base *b) { return dynamic_cast<Derived *>(b) != nullptr; }
namespace std { class type_info { public: virtual ~type_info(); bool operator==(const type_info&) const noexcept; }; }
bool same_type(Base &x, Base &y) { return typeid(x) == typeid(y); }
void inline_asm() { asm("nop"); }
bool cas_ptr(int **p, int **e, int *d) {
  return __atomic_compare_exchange_n(p, e, d, false, 5, 5);
}
bool cas_int(int *p, int *e, int d) {
  return __atomic_compare_exchange_n(p, e, d, false, 5, 5);
}
int overloaded(int x) { return x; }
int overloaded(long x) { return (int)x; }
int unknown_builtin(unsigned x) { return __builtin_popcount(x); }
long known_builtin(long x) { return __builtin_expect(x, 0); }
int flat_switch(int x) { switch (x) { case 0: return 1; default: return 0; } }
int nested_case(int x) { switch (x) { case 0: { case 1: return 1; } default: return 0; } }
int case_after_decl(int x) { switch (x) { case 0: int y; y = 1; return y; case 1: return 1; } return 0; }
int with_try(int x) { try { return x; } catch (...) { return 0; } }
void with_throw() { throw 1; }
}}.

Eval vm_compute in supported.report.run source
  [ "by_value(Bits)"; "by_value_virt(Virt)"; "by_pointer(Bits*)"; "through_field(HasBits*)"; "linked(Node)"
  ; "static_local()"; "calls_static_local()"; "use_union(U)"; "arrow_union(U*)"
  ; "read_union(U*)"; "nested_write(N*, int)"; "array_write(N*, int)"; "preinc_union(U*)"
  ; "compound_union(U*)"; "address_union(U*)"; "write_through(U*)"; "nested_read(N*)"
  ; "member_union_write(W*)"; "member_union_read(W*)"; "anon_write(AnonU*)"; "anon_read(AnonU*)"
  ; "struct_member_assign(N*, P)"; "nested_struct_assign(W2*, P)"; "explicit_assign(N*, P)"
  ; "whole_union_assign(U*, U*)"; "member_union_assign(W*, U)"
  ; "arrow_bits(Bits*)"; "plain_member(Mixed*)"; "address_only()"; "call_through(Bits*)"; "read_volatile(volatile int*)"
  ; "volatile_local()"; "dyn(Base*)"; "same_type(Base&, Base&)"; "inline_asm()"; "cas_ptr(int**, int**, int*)"
  ; "cas_int(int*, int*, int)"; "overloaded(int)"; "overloaded(long)"
  ; "unknown_builtin(unsigned int)"; "known_builtin(long)"; "flat_switch(int)"
  ; "nested_case(int)"; "case_after_decl(int)"; "with_try(int)"; "with_throw()"
  ; "Anon::Anon()"; "Bits"; "HasBits"; "Node"; "U"; "missing()" ]%pstring.

(** [all] reports on every non-template entity, without resolving names. *)
Eval vm_compute in
  List.map (fun e => (supported.report.resolved e, supported.report.status e))
    (supported.report.all source).

(** [check] keeps only [Unsupported] gaps. *)
Eval vm_compute in supported.check.translation_unit source.

(** * The semantics gets stuck where [supported] fails

    Statements are cut short: these listings guard against rules being added or
    removed, not against their exact shape. *)
Set Printing Depth 5.

(** Every [UNSUPPORTED] in the semantics. A new one may need a [Fail] in
    [supported.v]. *)
Search UNSUPPORTED.

(** The only rule for inline assembly is for volatile blocks. *)
Search Sasm -"_ind" -"_rec" -"_rect" -"_sind".

(** No rule: lvalue bitcasts, unsupported casts. *)
Search Clvaluebitcast -"_ind" -"_rec" -"_rect" -"_sind".
Search Cunsupported -"_ind" -"_rec" -"_rect" -"_sind".

(** Exceptions: no rule for [throw]. The only rule for [try], [wp_try], runs
    the try-block and not the handlers. *)
Search Ethrow -"_ind" -"_rec" -"_rect" -"_sind".
Search Erethrow -"_ind" -"_rec" -"_rect" -"_sind".
Search Stry -"_ind" -"_rec" -"_rect" -"_sind".

(** Nothing establishes [static_initialized], which static locals need. *)
Search static_initialized.

(** Compare-exchange has rules for integers and booleans only. *)
Search "compare_exchange".

(** Changing a union's active member has no rule. *)
Locate union_change.

(** Each remaining [Gap Unsupported] in [supported.v] mirrors one of these. *)
Section stuck.
  Context `{Σ : cpp_logic} {σ : genv} (tu : translation_unit).

  (** [Defaulted] bodies: methods of non-union classes, and constructors of
      non-union classes other than the copy and move constructors that
      [defaulted_copy.inits] supports, not destructors. They are unused, as
      clang defines used ones, so [report] gives them no verdict ("not
      elaborated"). A union's defaulted copy/move operations have
      [wp_union_copy] semantics instead. *)
  Example defaulted_method (m : Method) st args Q :
    m.(m_body) = Some Defaulted ->
    tu.(types) !! m.(m_class) = Some (Gstruct st) ->
    wp_method tu m args Q = UNSUPPORTED "wp_method: defaulted methods"%bs.
  Proof.
    rewrite wp_method.unlock /= => -> ->.
    by case: args => [|? [|? [|??]]].
  Qed.

  Example defaulted_ctor (c : Ctor) st thisp args Q :
    c.(c_body) = Some Defaulted ->
    tu.(types) !! c.(c_class) = Some (Gstruct st) ->
    defaulted_copy.inits tu c.(c_class) st c.(c_params) = None ->
    wp_ctor tu c (thisp :: args) Q = UNSUPPORTED
      "wp_ctor: defaulted struct constructor: not a supported copy or move constructor"%bs.
  Proof.
    rewrite wp_ctor.unlock /= => -> -> ->.
    by case: args => [|? [|??]].
  Qed.

  (** Indirect member initialization (members of anonymous structs/unions). *)
  Example indirect_init ρ cls this (m : Member) ms x path f e Q :
    wpi_members tu ρ cls this
      [{| init_path := InitIndirect ((m.(mem_name), x) :: path) f; init_init := e |}]
      (m :: ms) Q
    ⊢ False.
  Proof. rewrite /= bool_decide_true //. apply UNSUPPORTED_elim. Qed.

  (** [switch] bodies that [walk.switch_cases] rejects. *)
  Lemma switch_cases_stuck Ldef b :
    walk.switch_cases b = false -> wp_switch_block Ldef b = None.
  Proof.
    elim: b Ldef => [//|s b IH] Ldef.
    destruct s; cbn [walk.switch_cases wp_switch_block]; try destruct Ldef; move=> H.
    all: try by rewrite IH.
    all: try done.
    all: move: H; case: (is_decl _) => H; first by rewrite H.
    all: move: H; case: (no_case _) => //= H; by apply IH.
  Qed.

  (** A labeled or attributed declaration is a declaration: no [case] may
      follow it, as for a bare one. *)
  Example switch_labeled_decl Ldef l ds sb ss :
    wp_switch_block Ldef (Slabeled l (Sdecl ds) :: Scase sb :: ss) = None.
  Proof. done. Qed.
  Example switch_attributed_decl Ldef attrs ds sb ss :
    wp_switch_block Ldef (Sattr attrs (Sdecl ds) :: Scase sb :: ss) = None.
  Proof. done. Qed.

  (** Volatile objects cannot be initialized. *)
  Example volatile_default_init ty p Q :
    default_initialize tu (Tvolatile ty) p Q
    -|- |={⊤}=> UNSUPPORTED "default initialize volatile"%pstring.
  Proof. by rewrite default_initialize.unlock. Qed.
End stuck.

(** * Label names are unique in a function body

    The logic finds the target of a [goto] by the label's name, so the
    support report rejects a body that defines a label name twice, at any
    depth; several labels on one statement count separately. *)
#[local] Open Scope pstring_scope.

Example labels_unique_nested e :
  walk.labels_unique
    (Sseq [ Slabeled "L" (Sseq [])
          ; Sif None None e (Sseq [Slabeled "M" (Slabeled "L" Sbreak)]) (Sseq []) ])
  = walk.FAIL "duplicate label: L".
Proof. by vm_compute. Qed.
Example labels_unique_same_stmt :
  walk.labels_unique (Slabeled "L" (Slabeled "L" Sbreak)) = walk.FAIL "duplicate label: L".
Proof. by vm_compute. Qed.
Example labels_unique_distinct e :
  walk.labels_unique
    (Slabeled "L" (Slabeled "M" (Swhile None e (Sseq [Slabeled "N" Sbreak]))))
  = walk.OK.
Proof. by vm_compute. Qed.
