Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import stdpp.fin_maps.

(** * Different entities with one structured name

Structured names lose some parts of the C++ name: <<noexcept>> on a
function type and a nested <<__restrict>>. Two different entities can then get
one name (SkyLabsAI/BRiCk#633). Clang's Itanium mangled name keeps these
parts, and cpp2v prints it for each symbol ([Dlink]) and each record and enum
type ([Dtype_link]). If a name has two mangled names in one unit, [cpp.prog]
drops the symbol (to [dropped_symbols]) or makes the type [Gunsupported]. A
collision thus gives incompleteness, not wrong facts. *)

cpp.prog tu flags "-std=c++20" prog cpp:{{
  struct C {
    int f(void ( *)());
    int f(void ( *)() noexcept) { return 1; }
    int h(int **);
    int h(int *__restrict *) { return 2; }
  };

  template <class T> struct Tag { int a; };
  Tag<int **> u{3};
  Tag<int *__restrict *> v{4};
  Tag<void ( *)()> x{1};
  Tag<void ( *)() noexcept> y{2};
  Tag<int> ok{0};

  template <class T> int r(T) { return 1; }
  template <class T> long r(T) { return 2; }
  int (*pr)(int) = &r<int>;
  long (*qr)(int) = &r<int>;

  __attribute__((target("sse2"))) int mv();
  __attribute__((target("default"))) int mv() { return 2; }
}}.

#[local] Definition fnptr : type :=
  Tptr (Tfunction type CC_C Ar_Definite Tvoid []).
#[local] Definition C : name := Nglobal (Nid "C").
#[local] Definition C_f : name :=
  Nscoped C (Nfunction function_qualifiers.N "f" [fnptr]).
#[local] Definition C_h : name :=
  Nscoped C (Nfunction function_qualifiers.N "h" [Tptr (Tptr Tint)]).
#[local] Definition Tag (t : type) : name :=
  Ninst (Nglobal (Nid "Tag")) [Atype t].

(** ** Functions (SkyLabsAI/BRiCk#633)

The declared [C::f] (with a function-pointer parameter) and the defined
[C::f] (with a <<noexcept>> function-pointer parameter) get one name. Without the check, the name gets the body of the defined function,
and a call to the declared function uses that body. *)
Example overloads_dropped :
  tu.(symbols) !! C_f = None /\ tu.(symbols) !! C_h = None.
Proof. split; vm_compute; reflexivity. Qed.

Example overloads_recorded :
  bool_decide (C_f ∈ tu.(dropped_symbols)) &&
  bool_decide (C_h ∈ tu.(dropped_symbols)) = true.
Proof. vm_compute. reflexivity. Qed.

(** Function template instances: [Nfunction] has no return type
    (SkyLabsAI/BRiCk#461), so the instances [r<int>] of the two templates get
    one name, with two mangled names. *)
#[local] Definition r_int : name :=
  Ninst (Nglobal (Nfunction function_qualifiers.N "r" [Tint])) [Atype Tint].

Example instances_dropped :
  tu.(symbols) !! r_int = None /\ bool_decide (r_int ∈ tu.(dropped_symbols)) = true.
Proof. split; vm_compute; reflexivity. Qed.

(** ** Types

[Tag<int**>] and [Tag<int* __restrict*>] get one name, and their definitions
are equal. Without the check, BRiCk treats them as one type, so an access to
one through the other (undefined in C++) has a proof. *)
#[local] Definition is_unsupported (d : option GlobDecl) : bool :=
  if d is Some (Gunsupported _) then true else false.

Example colliding_types_unsupported :
  is_unsupported (tu.(types) !! Tag (Tptr (Tptr Tint))) &&
  is_unsupported (tu.(types) !! Tag fnptr) = true.
Proof. vm_compute. reflexivity. Qed.

(** A type with one mangled name is kept. *)
Example other_type_kept :
  if tu.(types) !! Tag Tint is Some (Gstruct _) then True else False.
Proof. vm_compute. exact I. Qed.

(** ** Function multiversioning

The <<target>> versions of [mv()] (a Clang extension) have one mangled name.
CodeGen gives each version its own symbol, and a resolver selects a version at
run time. The parser merges the declaration of the <<sse2>> version with the
definition of the <<default>> version, so without a check [mv()] gets the body
of the <<default>> version. cpp2v adds the version attribute to the link name,
so the name has two link names and [mv()] is dropped. *)
#[local] Definition mv : name := Nglobal (Nfunction function_qualifiers.N "mv" []).

Example multiversion_dropped :
  tu.(symbols) !! mv = None /\ bool_decide (mv ∈ tu.(dropped_symbols)) = true.
Proof. split; vm_compute; reflexivity. Qed.
