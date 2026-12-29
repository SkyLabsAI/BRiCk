(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * Programs that the type checker accepts, and ASTs that it rejects

    [#[check_types]] fails if the type checker ([syntax/typed.v]) rejects one
    of the functions of the program. The rejected ASTs are written by hand,
    since they are not ASTs of C++ programs. *)

(** Computes each case of a goal that uses [Forall]. [vm_compute] comes last: it
    does not terminate in a reasonable time under the binder of [Forall]. *)
#[local] Ltac solve_cases :=
  repeat first [apply Forall_cons_2 | apply Forall_nil_2 | split];
  vm_compute; reflexivity.

(** ** Statement expressions *)

#[check_types]
cpp.prog statement_expressions flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int a; S(int); S(const S &); ~S(); };
struct Agg { int a; int b; };
typedef const Agg CAgg;
enum E { e0, e1 };
typedef int X __attribute__((aligned(16)));
void v();
int g(int);
const int const_int();
const S const_class();
int &ref();
const S &class_ref();
extern volatile int vol;
extern int arr[3];

int local() { return ({ int x = 3; x; }); }
int null_before() { return ({ ; int x = 3; x; }); }
int nested() { return ({ int x = ({ int y = 1; y; }); x + 1; }); }
int only_nested() { return ({ ({ 1; }); }); }
int assignment() { return ({ int x; x = 3; }); }
int as_argument() { return g(({ int y = 1; y; })); }
int as_condition() { if (({ bool b = true; b; })) return 1; return 0; }
int with_return(int n) { return ({ if (n) return 1; 3; }); }

/* The operand has qualifiers. */
int const_operand() { return ({ const int x = 3; x; }); }
int volatile_operand() { return ({ vol; }); }
int const_call() { return ({ const_int(); }); }
int const_cast_to_int() { return ({ static_cast<const int>(3); }); }
const char *pointer_to_const() { return ({ "ab"; }); }

/* Other types. */
E enumerator() { return ({ const E e = e1; e; }); }
double floating() { return ({ 1.5; }); }
decltype(nullptr) null_pointer() { return ({ nullptr; }); }
int reference() { return ({ ref(); }); }
int *array() { return ({ arr; }); }
int (*function())(int) { return ({ g; }); }
int aligned() { return ({ X x = 3; x; }); }

/* A class type. */
S class_copy() { return ({ S s(1); s; }); }
S class_const_copy() { return ({ const S s(1); s; }); }
S class_move() { return ({ S s(1); static_cast<S &&>(s); }); }
S class_prvalue() { return ({ S(1); }); }
S class_const_prvalue() { return ({ const_class(); }); }
S class_from_ref() { return ({ class_ref(); }); }
Agg aggregate() { return ({ CAgg{1, 2}; }); }
int class_member() { return ({ S(1); }).a; }

/* The type void, or no value. */
void void_call() { ({ v(); }); }
void void_return() { return ({ v(); }); }
void void_cast() { ({ (void)3; }); }
void empty() { ({ }); }
void null() { ({ ; }); }
void last_declaration() { ({ 1; int y; }); }
void last_typedef() { ({ 1; typedef int T; }); }
void last_block() { ({ 1; { 2; } }); }
void last_empty_block() { ({ 1; { } }); }
void last_if(int n) { ({ if (n) 1; else 2; }); }
void last_loop(int n) { ({ do n--; while (n); }); }

/* The last statement has labels or attributes. */
int label() { return ({ goto L; L: 3; }); }
int labels() { return ({ goto L; L: M: 3; }); }
int label_class() { return ({ goto L; L: S(3); }).a; }
void label_null() { ({ goto L; 3; L: ; }); }
void label_block() { ({ goto L; L: { 3; } }); }
int attribute() { return ({ [[likely]] g(3); }); }
int label_attribute() { return ({ goto L; L: [[likely]] g(3); }); }
void attribute_void() { ({ [[likely]] v(); }); }

/* cpp2v does not support local labels. */
int local_label() { return ({ __label__ L; goto L; L: 3; }); }

template <typename T> T instance(T t) { return ({ const T u = t; u; }); }
int instances() { return instance(3) + instance(S(3)).a; }
}}.

(** Since Clang 22, a null statement at the end of a statement expression gives
    it the type <<void>>. For earlier versions, it has no effect. *)
#[check_types]
cpp.prog last_null_statement flags "-Wno-everything" prog cpp:{{
void last_null() { ({ int x = 3; x; ; }); }
void last_nulls() { ({ int x = 3; x; ; ; }); }
void label_last_null() { ({ goto L; L: 3; ; }); }
}}.

Section reject.
  #[local] Definition type_of (e : Expr) : option decltype :=
    trace.runO (typed.decltype.of_expr empty e).

  #[local] Definition three : Stmt := Sexpr (Eint 3 Tint).
  #[local] Definition x : VarDecl := Dvar "x" Tint (Some (Eint 3 Tint)).

  (** [accepts ss t] and [rejects ss t]: the block [ss] can be, or cannot be, a
      statement expression of type [t]. *)
  #[local] Notation accepts ss t :=
    (type_of (Estmt (Sseq ss) t) = Some t) (only parsing).
  #[local] Notation rejects ss t :=
    (type_of (Estmt (Sseq ss) t) = None) (only parsing).

  Goal accepts [three] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three] Tbool. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three] Tvoid. Proof. vm_compute. reflexivity. Qed.
  (** The type of a statement expression is not a reference and has no
      cv-qualifiers. *)
  Goal rejects [three] (Tref Tint). Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three] (Tconst Tint). Proof. vm_compute. reflexivity. Qed.
  (** The value of the last statement is a prvalue. *)
  Goal accepts [Sdecl [x]; Sexpr (Ecast Cl2r (Evar "x" Tint))] Tint.
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sdecl [x]; Sexpr (Evar "x" Tint)] Tint.
  Proof. vm_compute. reflexivity. Qed.
  (** Only the last statement has an effect on the type. *)
  Goal accepts [three; Sexpr (Ebool true)] Tbool. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three; Sexpr (Ebool true)] Tint. Proof. vm_compute. reflexivity. Qed.
  (** These statements do not have a value. *)
  Goal rejects [] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sskip] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three; Sdecl [x]] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sseq [three]] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Slabeled "L" (Sseq [three])] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three; Slabeled "L" Sskip] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sif None None (Ebool true) three three] Tint.
  Proof. vm_compute. reflexivity. Qed.
  (** Labels and attributes do not change the type. *)
  Goal rejects [Slabeled "L" three] Tbool. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [Sattr ["likely"%pstring] three] Tvoid. Proof. vm_compute. reflexivity. Qed.
  (** A null statement at the end: the two results are correct
      ([last_null_statement]). *)
  Goal accepts [three; Sskip; Sskip] Tint. Proof. vm_compute. reflexivity. Qed.
  Goal accepts [three; Sskip; Sskip] Tvoid. Proof. vm_compute. reflexivity. Qed.
  Goal rejects [three; Sskip; Sskip] Tbool. Proof. vm_compute. reflexivity. Qed.
  (** The statements of the block are checked. *)
  Goal rejects [Sexpr (Evar "x" Tint); three] Tint. Proof. vm_compute. reflexivity. Qed.
  (** The variables of the block are not visible after it. *)
  Goal type_of (Ecomma (Estmt (Sseq [Sdecl [x]]) Tvoid) (Evar "x" Tint)) = None.
  Proof. vm_compute. reflexivity. Qed.
End reject.

(** ** References and pointers to <<const>> arrays *)

#[check_types]
cpp.prog const_arrays flags "-std=c++20 -Wno-everything" prog cpp:{{
typedef int B[2];
typedef const int CB[2];
typedef int B3[3][2];
typedef int A16[3] __attribute__((aligned(16)));
struct S { int a; S(); S(const S &); ~S(); };
typedef S SB[2];

void byref(const B &);
void byref_c(CB &);
void byrref(const B &&);
void bycv(const volatile B &);
void byptr(const B *);
void byptrptr(const B *const *);
void byref3(const B3 &);
void byref16(const A16 &);
void byrefS(const SB &);
void byvariadic(const B &, ...);
template <typename T> void byT(const T &);
template <int N> void byN(const int (&)[N]);
const B &ref();
const B *ptr();
const B *&refptr();
extern B b;
extern const B cb;
extern B3 b3;
extern const B3 cb3;
extern const SB csb;

void temporary() { byref(B{1, 2}); byref(CB{1, 2}); byref_c(B{1, 2}); byrref(B{1, 2}); }
void lvalue() { byref(b); byref(cb); byref_c(b); byref_c(cb); bycv(b); bycv(cb); }
void local() { B x; const B y = {1, 2}; CB z = {1, 2}; byref(x); byref(y); byref(z); }
void pointer() { byptr(&b); byptr(&cb); const B *p = &b; byptrptr(&p); byref(*p); }
void two_dimensions() { byref3(b3); byref3(cb3); byref(b3[0]); byref(cb3[1]); byptr(b3); byptr(cb3); }
void alignment() { A16 x; const A16 y = {1}; byref16(x); byref16(y); }
void class_elements() { SB s; byrefS(s); byrefS(csb); byrefS(SB{}); }
void variadic() { byvariadic(b, 1); byvariadic(cb); }
void templates() { byT(b); byT(cb); byN(b); byN(cb); }
void parameters(const B &r, const B *p) { byref(r); byref(*p); byptr(&r); byptr(p); }
void function_pointers() { void (*f)(const B &) = byref; f(b); f(cb); f(B{1, 2}); }
void lambda() { const B x = {1, 2}; auto l = [x](const B &y) { byref(x); return y[0]; }; l(b); l(cb); }
void range() { for (const auto &x : cb3) byref(x); }
void bindings() { auto &[x, y] = cb; const auto &[z, w] = b; auto [u, v] = cb; }

/* A function type gives the qualifiers to the elements. */
int results() { return ref()[0] + (*ptr())[1]; }
void variables() { const B &r = ref(); const B *p = ptr(); p = ptr(); p = &cb; refptr() = ptr(); ++refptr(); }
void casts() { const B &r = static_cast<const B &>(ref()); const B *p = static_cast<const B *>(ptr()); }
const B &conditional(bool c) { return c ? *ptr() : ref(); }
const B *conditional_pointer(bool c) { return c ? ptr() : &cb; }
int statement_expression() { return (*({ ptr(); }))[0]; }

struct F {
  B f; const B cf; const B &r; const B *p;
  F(const B &x) : f{1, 2}, cf{1, 2}, r(x), p(&x) {}
  void m(const B &) const;
  void operator()(const B &);
  F &operator<<(const B &);
  const B &get() const { return f; }
};
struct G : F { using F::F; };
void members(F &f, const F &cf) {
  byref(f.f); byref(cf.f); byref(f.cf); byref(cf.r); byref(*cf.p); byref(f.get());
  f.m(b); cf.m(cb); f(b); f(cb); f << b << cb;
  F f1(b); F f2(cb); G g(b);
}
}}.

Section reject.
  (** [accepts dt t] and [rejects dt t]: an expression of type [t] can, or
      cannot, initialize a variable of type [dt]. *)
  #[local] Definition initialize (dt t : decltype) : option decltype :=
    type_of (Estmt (Sseq [Sdecl
      [Dvar "x" dt (Some (Ecast (Cnoop t) (Eint 0 Tint)))]]) Tvoid).
  #[local] Notation accepts dt t := (initialize dt t = Some Tvoid) (only parsing).
  #[local] Notation rejects dt t := (initialize dt t = None) (only parsing).

  #[local] Definition B : type := Tarray Tint 2.
  (** The two forms of <<const B>>. *)
  #[local] Definition consts : list type := [Tconst B; Tarray (Tconst Tint) 2].

  Goal Forall (fun dt => Forall (fun t =>
    accepts (Tref dt) (Tref t) /\ accepts (Tref dt) (Trv_ref t) /\
    accepts (Trv_ref dt) (Trv_ref t) /\ accepts (Tptr dt) (Tptr t))
    (B :: consts)) consts.
  Proof. solve_cases. Qed.

  Goal Forall (fun c =>
    (** The initialization removes <<const>>. *)
    rejects (Tref B) (Tref c) /\ rejects (Trv_ref B) (Trv_ref c) /\
    rejects (Tptr B) (Tptr c) /\
    (** The initialization removes <<volatile>>. *)
    rejects (Tref c) (Tref (Tvolatile B)) /\
    rejects (Tptr c) (Tptr (Tarray (Tvolatile Tint) 2)) /\
    (** A different length or type of the elements. *)
    rejects (Tref c) (Tref (Tarray Tint 3)) /\
    rejects (Tptr c) (Tptr (Tarray Tuint 2)) /\
    rejects (Tref c) (Tref Tint) /\
    (** An array is not an array of arrays. *)
    rejects (Tref c) (Tref (Tarray B 1)) /\
    (** The value category is not correct. *)
    rejects (Trv_ref c) (Tref c) /\ rejects (Tref c) c /\
    (** A <<const>> below a pointer needs a conversion. *)
    rejects (Tptr (Tptr c)) (Tptr (Tptr B)) /\
    rejects (Tref (Tptr c)) (Tref (Tptr B))) consts.
  Proof. solve_cases. Qed.

  (** A reference that is not to <<const>> does not bind to an xvalue, and a
      reference to <<const volatile>> does not either. *)
  Goal Forall (fun t => rejects (Tref t) (Trv_ref B))
    [B; Tvolatile B; Tqualified QCV B; Tarray (Tqualified QCV Tint) 2;
     Tconst (Tarray (Tvolatile Tint) 2)].
  Proof. solve_cases. Qed.
  Goal rejects (Tref (Tqualified QCV Tint)) (Trv_ref Tint).
  Proof. vm_compute. reflexivity. Qed.

  (** [Ederef] gives the type of the pointee. *)
  Goal Forall (fun c =>
    type_of (Ederef (Ecast (Cnoop (Tptr c)) Enull) (Tconst B)) = Some (Tref (Tconst B)) /\
    type_of (Ederef (Ecast (Cnoop (Tptr c)) Enull) B) = None /\
    type_of (Ederef (Ecast (Cnoop (Tptr B)) Enull) c) = None) consts.
  Proof. solve_cases. Qed.
End reject.

(** ** Prvalues with cv-qualifiers

    The type of a prvalue does not have cv-qualifiers, unless it is a class or
    array type. *)

#[check_types]
cpp.prog const_calls flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int a; S(int); S(const S &); ~S(); const int member() const; const int operator+(int) const; };
const int f();
const bool b();
int *const p();
const S s();
extern int i;
extern int arr[3];
int g(int);
int by_rvalue(int &&);
int by_const(const int &);
template <typename T> int by_forwarding(T &&);

int unary() { return -f() + ~f() + +f() + -S(1).member() + -(S(1) + 1); }
bool logical() { return !b() || b() && b(); }
int conditional() {
  return (i ? f() : 1) + (i ? 1 : f()) + (i ? f() : f()) + (i ? s() : s()).a + (i ? s() : S(1)).a;
}
int pointers() { delete p(); return *p() + p()[1] + arr[f()]; }
int assignment() { i = f(); i += f(); return g(f()); }
int temporaries() {
  static_cast<int &&>(f()); int x = by_const(f()); by_forwarding(s());
  return by_rvalue(f()) + by_forwarding(f());
}
}}.

(** The same applies to an explicit cast. *)
#[check_types]
cpp.prog const_casts flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int a; S(int); S(const S &); ~S(); };
enum E { e0, e1 };
enum class F : short { f0, f1 };
typedef const E CE;
typedef const F CF;
typedef const S CS;
typedef const int CI;
E value();
const E const_value();

E static_casts(double d, F f) {
  static_cast<const E>(value()); static_cast<const E>(const_value()); static_cast<E>(const_value());
  static_cast<volatile E>(1); static_cast<const volatile E>(1); static_cast<const E>(d); static_cast<const E>(f);
  return static_cast<const E>(1);
}
E other_casts() { (const E)1; CE(1); CE{e1}; CE(); CE{}; return CE(const_value()); }
F scoped() { (const F)1; CF(1); CF{1}; CF(); return static_cast<const F>(1); }
const E &references(E &e) { const_cast<const E &>(e); static_cast<const E &&>(CE(1)); return static_cast<const E &>(e); }
int operands() {
  if (CE(1)) return CE(1) + 1;
  switch (CE(1)) { case e0: return CE(1) == e1; }
  switch (CF(1)) { case F::f0: return CF(1) == F::f1; }
  return ({ CE(1); });
}
int other_types() { return static_cast<const int>(1) + CI(1) + CS(1).a + static_cast<const S>(1).a; }
template <typename T> T instance(int n) { return static_cast<const T>(n); }
int instances() { return instance<E>(1) + (int)instance<F>(1) + instance<int>(1) + instance<S>(1).a; }
}}.

Section reject.
  (** [cast t e]: <<static_cast<t>(...)>>, where the operand has the type [e]. *)
  #[local] Definition cast (t e : type) : option decltype :=
    type_of (Eexplicit_cast cast_style.static t (Ecast (Cnoop e) (Eint 1 Tint))).
  #[local] Definition E : type := Tenum "E".

  Goal cast (Tconst E) E = Some E. Proof. vm_compute. reflexivity. Qed.
  (** cpp2v prints this operand for <<CE{1}>>. *)
  Goal cast (Tconst E) (Tconst E) = Some E. Proof. vm_compute. reflexivity. Qed.
  Goal cast (Tconst E) (Tenum "F") = None. Proof. vm_compute. reflexivity. Qed.
  Goal cast (Tconst E) Tint = None. Proof. vm_compute. reflexivity. Qed.
  Goal cast (Tref (Tconst E)) (Tref E) = None. Proof. vm_compute. reflexivity. Qed.
  Goal cast (Trv_ref (Tconst E)) (Trv_ref E) = None. Proof. vm_compute. reflexivity. Qed.
  (** A class type keeps its cv-qualifiers. *)
  Goal cast (Tconst (Tnamed "S")) (Tconst (Tnamed "S")) = Some (Tconst (Tnamed "S")).
  Proof. vm_compute. reflexivity. Qed.
End reject.

(** ** Updates of <<volatile>> objects *)

#[check_types]
cpp.prog volatile_updates flags "-std=c++20 -Wno-everything" prog cpp:{{
extern volatile int i;
extern int *volatile p;
extern volatile float f;
struct Bits { volatile int b : 3; int c : 3; };
void increments() { ++i; i++; --i; i--; ++p; p++; ++f; f--; }
void assignments() { i = 3; i += 1; i -= i; p += 1; f *= 2; i <<= 1; }
void bitfields(Bits &x, volatile Bits &y) { x.b++; ++x.b; x.b += 1; y.c--; --y.c; y.c -= 1; }
int results() { while (i--) { (++i)++; } switch (i++) { } return i++ + ++i + (i += 1); }
}}.

Section reject.
  (** An update of a <<const>> object. *)
  #[local] Definition update (f : Expr -> type -> Expr) (t : type) : option decltype :=
    type_of (f (Ecast (Cnoop (Tref t)) (Eint 0 Tint)) t).
  Goal Forall (fun f => Forall (fun t => update f t = None)
      [Tconst Tint; Tqualified QCV Tint])
    [Epreinc; Epostinc; Epredec; Epostdec; fun e => Eassign_op Badd e (Eint 1 Tint)].
  Proof. solve_cases. Qed.
  (** <<++>> and <<-->> are not possible for <<bool>>. *)
  Goal Forall (fun f => update f Tbool = None) [Epreinc; Epostinc; Epredec; Epostdec].
  Proof. solve_cases. Qed.
  (** The result of a postfix operator does not have cv-qualifiers. *)
  Goal type_of (Epostinc (Ecast (Cnoop (Tref (Tvolatile Tint))) (Eint 0 Tint)) Tint) = Some Tint.
  Proof. vm_compute. reflexivity. Qed.
End reject.

(** ** Declarations *)

#[check_types]
cpp.prog declarations flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int a; S(int); S(const S &); ~S(); };
typedef char C4[4];
typedef char A4[4] __attribute__((aligned(16)));

/* A declarator can use the variables before it. */
int declarators(int n) {
  int x = 1, *p = &x, **q = &p, &r = **q, a[2] = {x, r}, y = a[0];
  static int i = 1, j = i;
  S s(1), t(s), u = t;
  auto f = [](int k) { int l = k, m = l; return m; }, g = f;
  for (int i = 0, e = i + n; i < e; ++i) { int z = i, w = z; n -= w; }
  { int z = x, x = 4, w = x; y = w + z; }
  return y + g(j) + u.a;
}
/* A string literal initializes an array. */
void strings() {
  char s0[] = "abc"; char s1[4] = "abc"; char s2[10] = "abc"; char s3[] = {"abc"}; char s4[] = "";
  const char c0[] = "abc"; volatile char c1[] = "abc"; static char c2[] = "abc"; static const char c3[10] = "abc";
  unsigned char u0[] = "abc"; signed char u1[] = "abc"; unsigned char u2[] = u8"abc"; char8_t u3[] = u8"abc";
  wchar_t w0[] = L"abc"; char16_t w1[] = u"abc"; char32_t w2[] = U"abc";
  C4 t0 = "abc"; const C4 t1 = "a"; A4 t2 = "abc";
  const char (&r)[4] = "abc"; const char *p = "abc";
}
}}.

Section reject.
  #[local] Definition declare (ds : list VarDecl) : option decltype :=
    type_of (Estmt (Sseq [Sdecl ds]) Tvoid).
  #[local] Definition y : VarDecl := Dvar "y" Tint (Some (Ecast Cl2r (Evar "x" Tint))).
  Goal declare [x; y] = Some Tvoid. Proof. vm_compute. reflexivity. Qed.
  Goal declare [y; x] = None. Proof. vm_compute. reflexivity. Qed.

  (** [string t]: the initialization of a variable of type [t] from <<"abc">>. *)
  #[local] Definition string (t : type) : option decltype :=
    declare [Dvar "s" t (Some (Estring (literal_string.Build_t "abc" 1) Tchar))].
  Goal Forall (fun t => string t = Some Tvoid)
    [Tarray Tchar 4; Tarray Tchar 5; Tconst (Tarray Tchar 4); Tarray (Tconst Tchar) 4;
     Tref (Tconst (Tarray Tchar 4))].
  Proof. solve_cases. Qed.
  Goal Forall (fun t => string t = None)
    [Tarray Tchar 3; Tarray Tuchar 4; Tarray Twchar 4; Tref (Tarray Tchar 4);
     Tref (Tconst (Tarray Tchar 5)); Tptr (Tconst Tchar); Tchar].
  Proof. solve_cases. Qed.
  (** Only a string literal can initialize an array of characters. *)
  Goal declare [Dvar "s" (Tarray Tchar 4)
    (Some (Ecast (Cnoop (Tref (Tconst (Tarray Tchar 4)))) (Eint 0 Tint)))] = None.
  Proof. vm_compute. reflexivity. Qed.
End reject.

(** ** The GNU operator <<p ?: q>> *)

#[check_types]
cpp.prog gnu_conditional flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int a; S(int); S(const S &); ~S(); explicit operator bool() const; };
enum E { e0, e1 };
struct Bits { int b : 3; int c : 3; };
typedef int X __attribute__((aligned(16)));
int g(int);
const int const_int();
const S const_class();
const E const_enum();
int &&xvalue();
S &&class_xvalue();
extern int i, j;
extern const int ci;
extern volatile int vol;
extern int arr[3];
extern X al;

int rvalues() { return (i ?: 3) + (g(1) ?: j) + (const_int() ?: 3) + (i ?: const_int()) + (xvalue() ?: i); }
/* The result is an lvalue or an xvalue. */
int &lvalues() { return i ?: j; }
void assign() { (i ?: j) = 3; }
int glvalues() { return (ci ?: ci) + (vol ?: vol) + (al ?: al) + (xvalue() ?: xvalue()); }
int qualifiers() { return (i ?: ci) + (ci ?: i) + (vol ?: i) + (al ?: 3); }
int *pointers(int *p, int *q) { return (p ?: q) ?: p ?: nullptr; }
const void *pointer_conversion(int *p, const void *q) { return p ?: q; }
int *arrays(int *q) { return arr ?: q; }
int (*functions())(int) { return g ?: g; }
double floating(double d) { return (d ?: 1) + (d ?: 1.5); }
int enumerations(E e) { return (e ?: e1) + (const_enum() ?: e1); }
bool boolean(bool b) { return b ?: false; }
int bitfields(Bits &x) { (x.b ?: x.c) = 1; return (x.b ?: x.c) + (x.b ?: 3); }
S &class_lvalues(S &s, S &t) { return s ?: t; }
int class_values(S &s, const S &t) {
  return (s ?: S(1)).a + (S(1) ?: s).a + (S(1) ?: S(2)).a + (t ?: s).a +
         (const_class() ?: const_class()).a + (class_xvalue() ?: class_xvalue()).a;
}
int nested() { return i ?: g(i ?: j) ?: g((i ?: 1) ?: (j ?: 2)); }
int conditions() { if (i ?: j) return 1; while (i ?: 0) i--; switch (i ?: 1) { case 1: return 2; } return 0; }
int statement_expression() { return ({ int x = i; x; }) ?: ({ int x = j; x ?: 3; }); }
int global = i ?: 3;
template <typename T> T instance(T a, T b) { return a ?: b; }
int instances() { return instance(1, 2) + *instance(&i, &j) + instance(S(1), S(2)).a; }
}}.

(** The copy of an array uses the same node, [Eopaque_ref]. *)
#[check_types]
cpp.prog array_copies flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int a; S(); S(const S &); S(S &&); ~S(); };
struct Arrays { int a[3]; S s[2]; int m[2][3]; S ms[2][2]; const int c[2]; };
struct Nested { Arrays a[2]; S s; };
typedef int A16[3] __attribute__((aligned(16)));
struct Aligned { A16 a; S s; };
extern int a[3];
extern const int ca[3];
extern volatile int va[3];
extern S s[2];
extern const S cs[2];
extern int m[2][3];
extern const int cm[2][3];
extern S ms[2][2];

Arrays copy(const Arrays &x) { return x; }
Arrays move(Arrays &&x) { return static_cast<Arrays &&>(x); }
Nested copy_nested(const Nested &x) { return x; }
Nested move_nested(Nested &&x) { return static_cast<Nested &&>(x); }
Aligned copy_aligned(const Aligned &x) { return x; }
Aligned move_aligned(Aligned &&x) { return static_cast<Aligned &&>(x); }
void bindings() {
  auto [x0, x1, x2] = a; auto [y0, y1, y2] = ca; const auto [z0, z1, z2] = va;
  auto [t0, t1] = s; const auto [u0, u1] = cs; auto [v0, v1] = m; auto [w0, w1] = cm; auto [q0, q1] = ms;
}
void captures(const S (&r)[2], int (&&q)[3]) {
  int x[3]; const int y[2][3] = {}; S z[2][2]; A16 w;
  auto l = [r, q, x, y, z, w] { return r[0].a + q[0] + x[0] + y[0][0] + z[0][0].a + w[0]; };
  auto l2 = l; auto l3 = static_cast<decltype(l) &&>(l);
}
}}.

Section reject.
  #[local] Notation accepts e t := (type_of e = Some t) (only parsing).
  #[local] Notation rejects e := (type_of e = None) (only parsing).

  #[local] Definition one : Expr := Eint 1 Tint.
  #[local] Definition lvalue (t : type) : Expr := Ecast (Cnoop (Tref t)) one.
  #[local] Definition to_bool (e : Expr) : Expr := Ecast Cint2bool e.
  (** [gnu_cond e o q t]: <<e ?: q>>, where the condition and the second operand
      use the opaque value [o]. *)
  #[local] Definition gnu_cond (e o q : Expr) (t : type) : Expr :=
    Eif2 0 e (to_bool o) o q t.

  Goal accepts (gnu_cond one (Eopaque_ref 0 Tint) one Tint) Tint.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (gnu_cond (lvalue Tint) (Eopaque_ref 0 (Tref Tint)) (lvalue Tint) (Tref Tint)) (Tref Tint).
  Proof. vm_compute. reflexivity. Qed.
  (** The opaque value has the type and the value category of the common
      operand. *)
  Goal Forall (fun t => rejects (Eif2 0 one (to_bool (Eopaque_ref 0 t)) one one Tint))
    [Tuint; Tconst Tint; Tref Tint; Trv_ref Tint; Tptr Tint].
  Proof. solve_cases. Qed.
  Goal Forall (fun t => rejects (Eif2 0 (lvalue Tint) (to_bool (Eopaque_ref 0 t)) one one Tint))
    [Tint; Trv_ref Tint; Tref (Tconst Tint); Tref Tuint].
  Proof. solve_cases. Qed.
  (** The opaque value has the index of the node, and is not visible after
      it. *)
  Goal rejects (gnu_cond one (Eopaque_ref 1 Tint) one Tint).
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Eif2 0 (Eopaque_ref 0 Tint) (to_bool one) one one Tint).
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Ecomma (gnu_cond one (Eopaque_ref 0 Tint) one Tint) (Eopaque_ref 0 Tint)).
  Proof. vm_compute. reflexivity. Qed.
  (** The types of the operands and of the result agree. *)
  Goal rejects (gnu_cond one (Eopaque_ref 0 Tint) (Eint 3 Tuint) Tint).
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects (gnu_cond one (Eopaque_ref 0 Tint) one Tuint).
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects (gnu_cond (lvalue Tint) (Eopaque_ref 0 (Tref Tint)) one Tint).
  Proof. vm_compute. reflexivity. Qed.
  (** One operand or both operands can be a <<throw>>. *)
  #[local] Definition throws : Expr := Ethrow Tint None one.
  Goal accepts (gnu_cond one (Eopaque_ref 0 Tint) throws Tint) Tint /\
    accepts (Eif (Ebool true) one throws Tint) Tint /\
    accepts (Eif (Ebool true) throws (lvalue Tint) (Tref Tint)) (Tref Tint) /\
    accepts (Ebf_if (Ebool true) (Ebf_glvalue (lvalue Tint)) (Ebf_glvalue throws) (Tref Tint)) (Tref Tint) /\
    accepts (Eif (Ebool true) throws throws Tvoid) Tvoid.
  Proof. repeat split; vm_compute; reflexivity. Qed.
  Goal rejects (Eif (Ebool true) one throws Tuint) /\
    rejects (Eif (Ebool true) throws throws Tint) /\
    rejects (Eif (Ebool true) one (Eunsupported "other" Tvoid) Tint).
  Proof. repeat split; vm_compute; reflexivity. Qed.
  (** The condition is a scalar. *)
  Goal rejects (Eif2 0 one (Ecast C2void (Eopaque_ref 0 Tint)) one one Tint).
  Proof. vm_compute. reflexivity. Qed.

  (** [copy e t]: the initialization of <<int[2]>> from the array [e], where
      the opaque value has the type [t]. *)
  #[local] Definition copy (e : Expr) (t : type) : Expr :=
    Earrayloop_init 0 e 0 2
      (Ecast Cl2r (Esubscript (Eopaque_ref 0 t) (Earrayloop_index 0 Tulong) Tint))
      (Tarray Tint 2).
  #[local] Definition array : type := Tarray Tint 2.
  Goal accepts (copy (lvalue array) (Tref array)) array.
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (copy (lvalue (Tconst array)) (Tref (Tconst array))) array.
  Proof. vm_compute. reflexivity. Qed.
  Goal Forall (fun t => rejects (copy (lvalue (Tconst array)) t))
    [Tref array; Trv_ref (Tconst array); Tref (Tarray (Tconst Tint) 3)].
  Proof. solve_cases. Qed.
  (** The array [e] has the type of the result, without the cv-qualifiers. *)
  Goal Forall (fun t => rejects (copy (lvalue t) (Tref t)))
    [Tarray Tint 1; Tarray Tint 3; Tarray Tuint 2; Tarray (Tarray Tint 1) 2; Tptr Tint].
  Proof. solve_cases. Qed.
  (** The initializer of an element has the type of an element. *)
  #[local] Definition fill (e : Expr) : Expr :=
    Earrayloop_init 0 (lvalue array) 0 2 e array.
  Goal accepts (fill one) array. Proof. vm_compute. reflexivity. Qed.
  Goal Forall (fun e => rejects (fill e)) [Enull; Eint 1 Tuint; lvalue Tint; lvalue array].
  Proof. solve_cases. Qed.
  (** The number of iterations is the length of the array. *)
  Goal Forall (fun n =>
      rejects (Earrayloop_init 0 (lvalue array) 0 n
        (Ecast Cl2r (Esubscript (Eopaque_ref 0 (Tref array)) (Earrayloop_index 0 Tulong) Tint))
        array))
    [0%N; 1%N; 3%N].
  Proof. solve_cases. Qed.
End reject.

(** ** Dependent types

    The AST of a template does not have the implicit conversions of an
    expression with a dependent type, so the checker cannot compare such a type.
    It checks the other types. The programs are in the cram test
    [templates/dependent_types.t] of [cpp2v]. *)
Section dependent.
  (** The last declaration gives the block the type <<void>>. *)
  #[local] Notation accepts ss :=
    (type_of (Estmt (Sseq (ss ++ [Sdecl []])) Tvoid) = Some Tvoid) (only parsing).
  #[local] Notation rejects ss :=
    (type_of (Estmt (Sseq (ss ++ [Sdecl []])) Tvoid) = None) (only parsing).

  #[local] Notation T := (Tparam "T") (only parsing).
  #[local] Notation three := (Eint 3 Tint) (only parsing).
  #[local] Definition decl_t : Stmt := Sdecl [Dvar "t" T (Some three)].
  #[local] Definition undeclared : Expr := Evar "x" Tint.
  #[local] Notation Sif := (Sif None None) (only parsing).

  Goal accepts [decl_t; Sif (Evar "t" T) (Sexpr three) Sskip].
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects [decl_t; Sif (Evar "t" T) (Sexpr undeclared) Sskip].
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects [decl_t; Sif (Evar "u" T) (Sexpr three) Sskip].
  Proof. vm_compute. reflexivity. Qed.

  Goal accepts [decl_t; Sexpr (Eif (Ebool true) (Evar "t" T) three T)].
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects [decl_t; Sexpr (Eif (Ebool true) (Evar "t" T) undeclared T)].
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts [decl_t; Sexpr (Eif (Ebool true) (Evar "t" T) three Tint)].
  Proof. vm_compute. reflexivity. Qed.

  (** In an operator with a type-dependent operand, no operand has its implicit
      conversions. *)
  #[local] Definition decl_p : Stmt :=
    Sdecl [Dvar "p" (Tptr T) (Some Enull); Dvar "i" Tint (Some three);
           Dvar "c" (Tconst (Tptr T)) (Some Enull)].
  #[local] Definition p : Expr := Evar "p" (Tptr T).
  #[local] Definition i : Expr := Evar "i" Tint.
  #[local] Definition c : Expr := Evar "c" (Tconst (Tptr T)).
  (** <<p->n>> *)
  #[local] Definition p_n : Expr := Eunresolved_member (Ederef p T) (Nglobal (Nid "n")).
  Goal Forall (fun e => accepts [decl_p; Sexpr e])
    [Eassign p p (Tptr T); Eassign p c (Tptr T); Eassign p Enull (Tptr T);
     Eassign_op Badd p i (Tptr T); Epreinc p (Tptr T); Epostinc p (Tptr T);
     Eseqand i p; Ederef p T; Eunop Uplus p (Tptr T); Ebinop Badd p i (Tptr T);
     Eaddrof p_n; Eunresolved_binop Rassign p_n i].
  Proof. solve_cases. Qed.
  Goal Forall (fun e => rejects [decl_p; Sexpr e])
    [(** a subexpression *)
     Eassign p undeclared (Tptr T); Eassign_op Badd p undeclared (Tptr T); Eseqand undeclared p;
     Eaddrof (Eunresolved_member undeclared (Nglobal (Nid "n")));
     (** the operands are not type-dependent *)
     Eassign i i Tint; Eassign_op Badd i i Tint; Eseqand i i;
     (** the left operand is <<const>> or not an lvalue *)
     Eassign c p (Tconst (Tptr T)); Eassign_op Badd c i (Tconst (Tptr T));
     Epreinc c (Tconst (Tptr T)); Epostinc c (Tptr T);
     Eassign (Ecast Cl2r p) p (Tptr T); Epreinc (Ecast Cl2r p) (Tptr T);
     (** no conversion in any instance *)
     Eassign p three (Tptr T); Eassign i p Tint;
     (** the type of the result *)
     Eassign p p Tint; Epreinc p Tint; Ederef p Tint; Eunop Uplus p Tlonglong; Ederef i Tint].
  Proof. solve_cases. Qed.

  (** A number does not initialize a pointer, except for the literal <<0>>. *)
  Goal Forall (fun e => accepts [decl_t; Sdecl [Dvar "q" (Tptr T) (Some e)]])
    [Evar "t" T; Eint 0 Tint; Enull].
  Proof. solve_cases. Qed.
  Goal Forall (fun t => rejects [decl_t; Sdecl [Dvar "q" t (Some three)]])
    [Tptr Tint; Tptr T; Tconst (Tptr T)].
  Proof. solve_cases. Qed.

  (** <<sizeof(T)>> and a cast to <<int>> are not type-dependent. *)
  Goal Forall (fun e =>
      accepts [decl_t; Sdecl [Dvar "x" Tint (Some (Ecast (Cintegral Tint) e))]] /\
      rejects [decl_t; Sdecl [Dvar "x" (Tptr Tint) (Some e)]])
    [Esizeof (inl T) Tulong; Ecast (Cdependent Tint) (Evar "t" T)].
  Proof. solve_cases. Qed.

  (** The copy of an array: only the type of the elements is not known. *)
  #[local] Definition dependent_copy (len : N) (vc : type -> type) : Expr :=
    let a := Tarray T 2 in
    Earrayloop_init 0 (Ecast (Cnoop (Tref a)) three) 0 len
      (Ecast Cl2r (Esubscript (Eopaque_ref 0 (vc a)) (Earrayloop_index 0 Tulong) T)) a.
  Goal accepts [Sexpr (dependent_copy 2 Tref)] /\ rejects [Sexpr (dependent_copy 3 Tref)] /\
    rejects [Sexpr (dependent_copy 2 Trv_ref)].
  Proof. repeat split; vm_compute; reflexivity. Qed.
End dependent.

(** ** <<while>> and <<switch>> *)

#[check_types]
cpp.prog loops flags "-std=c++20 -Wno-everything" prog cpp:{{
struct S { int a; S(int); S(const S &); ~S(); explicit operator bool() const; };
struct ToInt { operator int() const; };
struct ToRef { operator const long &() const; };
enum E { e0, e1 };
enum Small : unsigned char { s0 };
enum class F : short { f0, f1 };
struct Bits { int b : 3; unsigned u : 32; long long l : 40; bool c : 1; E e : 2; F f : 2; };
int g(int);
const int const_int();
const bool const_bool();
const E const_enum();
const F const_scoped();
using Function = bool();
Function &&get_function();
typedef int Row[2];
const Row *rows();
extern volatile int vol;

void while_int(int n) { while (n) n--; while (n--); while (true) { break; } }
void while_pointer(int *p) { while (p) p++; while (+p) p++; }
/* A call that returns <<Function &&>> is an lvalue. */
void while_function() { while (get_function()()); }
const void return_const_void(int n) { while (true) return; }
/* The two forms of the type <<const Row>>. */
void while_row() { while (+rows()) break; }
void while_floating(double d) { while (d) d--; }
void while_enum(E e) { while (e) e = e0; }
void while_volatile() { while (vol); }
void while_class() { while (S(1)); }
void while_nested(int n) { while (n) { int x = n; while (x) { if (x == 3) continue; x--; } n--; } }
void while_and(int n) { while ((n = g(n)) > 0 && n < 3) { S s(n); s.a = n; } }
/* The variable is visible in the condition and in the body. */
void while_variable(int n, int *p) {
  while (int x = g(n)) n = x;
  while (const int x = g(n)) { n = x; }
  while (int *q = p) p = q + 1;
  while (S s = S(1)) s.a = 3;
}
/* A call that returns <<const bool>>. */
int const_bool_condition() {
  while (const_bool());
  do; while (const_bool());
  for (; const_bool(); );
  if (const_bool() && const_bool() || !const_bool()) return 1;
  return const_bool() ? 2 : 3;
}

int switch_int(int n) {
  switch (n) { case 1: return 2; case 2: { int x = 3; return x; } default: break; }
  switch (const_int()) { case 1 ... 3: return 1; }
  switch (vol) { }
  switch (n);
  return 0;
}
/* The integral promotions change the type of the condition. */
int switch_promotion(bool b, char c, signed char sc, short s, unsigned short us, wchar_t w, char16_t c16, char32_t c32) {
  switch (b) { case true: return 1; }
  switch (c) { case 'a': return 1; }
  switch (sc) { case 'a': return 1; }
  switch (s) { case 1: return 1; }
  switch (us) { case 1: return 1; }
  switch (w) { case L'a': return 1; }
  switch (c16) { case u'a': return 1; }
  switch (c32) { case U'a': return 1; }
  return 0;
}
int switch_long(unsigned u, long l, unsigned long ul, long long ll, __int128 i) {
  switch (u) { case 1: return 1; }
  switch (l) { case 1: return 1; }
  switch (ul) { case 1: return 1; }
  switch (ll) { case 1: return 1; }
  switch (i) { case 1: return 1; }
  switch (sizeof(u)) { case 4: return 1; }
  return 0;
}
int switch_enum(E e, Small s, F f) {
  switch (e) { case e0: return 1; case e1: return 2; }
  switch (s) { case s0: return 1; }
  switch (f) { case F::f0: return 1; case F::f1: return 2; }
  switch (const_enum()) { case e0: return 1; }
  switch (const_scoped()) { case F::f0: return 1; }
  return 0;
}
int switch_bitfield(Bits &x) {
  switch (x.b) { case 1: return 1; }
  switch (x.u) { case 1: return 1; }
  switch (x.l) { case 1: return 1; }
  switch (x.c) { case 1: return 1; }
  switch (x.e) { case 1: return 1; }
  switch (x.f) { case F::f0: return 1; }
  return 0;
}
int switch_class(ToInt i, ToRef r) {
  switch (i) { case 1: return 1; }
  switch (r) { case 1: return 1; }
  return 0;
}
/* The variables are visible in the condition and in the body. */
int switch_variable(int n) {
  switch (int x = g(n)) { case 1: return x; }
  switch (const short x = g(n)) { case 1: return x; }
  switch (F x = const_scoped()) { case F::f0: return (int)x; }
  switch (ToInt x = ToInt()) { case 1: return x; }
  switch (int x = g(n); x) { case 1: return x; }
  switch (S s(n); int x = s.a) { case 1: return x + s.a; }
  switch (n) { int x; case 1: x = 2; return x; case 2: x = 3; int y; y = x; }
  return 0;
}
int switch_body(int n) {
  switch (n) case 0: default: return 1;
  switch (n) { case 1: n++; [[fallthrough]]; case 2: [[likely]] return 3; }
  switch (n) { case 1: switch (n) { case 2: while (n) { n--; break; } } }
  while (n) { switch (n) { case 1: continue; case 2: break; default: return 3; } n--; }
  switch (n % 4) { case 0: do { n--; case 3: n--; case 2: n--; } while (n > 0); }
  return ({ switch (n) { case 1: n; } 3; });
}
template <typename T> int loop(T t) { while (t) { switch (t) { case 1: return 1; } t--; } return 0; }
int instances() { return loop(3) + loop(3ul) + loop<short>(3) + loop('a'); }
}}.

Section reject.
  (** [accepts s] and [rejects s]: the statement [s] is, or is not, correct in
      a function that returns <<void>>. *)
  #[local] Notation accepts s :=
    (type_of (Estmt (Sseq [s]) Tvoid) = Some Tvoid) (only parsing).
  #[local] Notation rejects s :=
    (type_of (Estmt (Sseq [s]) Tvoid) = None) (only parsing).

  #[local] Notation Swhile := (Swhile None) (only parsing).
  #[local] Notation Sswitch := (Sswitch None None) (only parsing).
  #[local] Definition read_x : Expr := Ecast Cl2r (Evar "x" Tint).
  #[local] Definition prvalue (t : type) : Expr := Ecast (Cnoop t) (Eint 0 Tint).
  #[local] Definition t : VarDecl := Dvar "t" (Tparam "T") (Some (Eint 3 Tint)).

  (** The body is checked. *)
  Goal accepts (Swhile (Ebool true) (Sexpr (Eint 3 Tint))). Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Swhile (Ebool true) (Sexpr read_x)). Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Swhile (Ebool true) (Sreturn (Some (Eint 3 Tint)))).
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (Sswitch (Eint 1 Tint) (Sseq [Scase (Exact 1); Sexpr (Eint 3 Tint)])).
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Sswitch (Eint 1 Tint) (Sseq [Scase (Exact 1); Sexpr read_x])).
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Sswitch (Eint 1 Tint) (Sseq [Sdefault; Sreturn (Some (Eint 3 Tint))])).
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Sswitch (Eint 1 Tint) (Sseq [Swhile (Ebool true) (Sexpr read_x)])).
  Proof. vm_compute. reflexivity. Qed.

  (** The condition is checked. *)
  Goal rejects (Swhile read_x Sskip). Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Sswitch read_x Sskip). Proof. vm_compute. reflexivity. Qed.

  (** The variables of the condition are not visible after the statement. *)
  Goal accepts (core.Swhile (Some x) read_x (Sexpr read_x)).
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Sseq [core.Swhile (Some x) read_x Sskip; Sexpr read_x]).
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (core.Sswitch None (Some x) read_x (Sexpr read_x)).
  Proof. vm_compute. reflexivity. Qed.
  Goal accepts (core.Sswitch (Some (Sdecl [x])) None read_x (Sexpr read_x)).
  Proof. vm_compute. reflexivity. Qed.
  Goal rejects (Sseq [core.Sswitch (Some (Sdecl [x])) None read_x Sskip; Sexpr read_x]).
  Proof. vm_compute. reflexivity. Qed.

  (** The type of the condition. *)
  Goal Forall (fun t => accepts (Swhile (prvalue t) Sskip))
    [Tbool; Tint; Tptr Tint; Tnullptr].
  Proof. solve_cases. Qed.
  Goal Forall (fun t => rejects (Swhile (prvalue t) Sskip))
    [Tvoid; Tnamed "S"; Tenum "F"; Tref Tbool; Trv_ref Tbool; Tarray Tint 2].
  Proof. solve_cases. Qed.
  Goal Forall (fun t => accepts (Sswitch (prvalue t) Sskip))
    [Tint; Tuint; Tlong; Tulonglong; Tint128_t; Tenum "F"].
  Proof. solve_cases. Qed.
  Goal Forall (fun t => rejects (Sswitch (prvalue t) Sskip))
    [Tbool; Tchar; Tuchar; Tshort; Tushort; Tfloat; Tptr Tint; Tnullptr; Tvoid;
     Tnamed "S"; Tref Tint; Trv_ref Tint].
  Proof. solve_cases. Qed.

  (** The body is checked also if the condition has a dependent type. *)
  Goal Forall (fun e => accepts (Sseq [Sdecl [t]; Swhile (Evar "t" (Tparam "T")) (Sexpr e)]) /\
      accepts (Sseq [Sdecl [t]; Sswitch (Evar "t" (Tparam "T")) (Sexpr e)]))
    [Eint 3 Tint; Evar "t" (Tparam "T")].
  Proof. repeat constructor; vm_compute; reflexivity. Qed.
  (** A pointer cannot be the condition of a <<switch>>, also if the pointee is
      dependent. *)
  Goal Forall (fun t => rejects (Sswitch (prvalue t) Sskip))
    [Tptr (Tparam "T"); Tconst (Tptr (Tparam "T")); Tref (Tptr (Tparam "T")); Tref (Tarray (Tparam "T") 2)].
  Proof. solve_cases. Qed.
  Goal Forall (fun e => rejects (Sswitch (Esizeof (inl (Tparam "T")) e) Sskip)) [Tint; Tbool] /\
    accepts (Sswitch (Esizeof (inl (Tparam "T")) Tulong) Sskip).
  Proof. split; [solve_cases|vm_compute; reflexivity]. Qed.
  Goal rejects (Sseq [Sdecl [t]; Swhile (Evar "t" (Tparam "T")) (Sexpr read_x)]) /\
    rejects (Sseq [Sdecl [t]; Sswitch (Evar "t" (Tparam "T")) (Sexpr read_x)]).
  Proof. split; vm_compute; reflexivity. Qed.
End reject.
