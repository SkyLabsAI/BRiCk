(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * <<offsetof>>

    Clang checks each [static_assert] below. [offset_of], the function that
    [wp_operand_offsetof] uses, must give the same offsets. *)

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu -Wno-invalid-offsetof" prog cpp:{{
  struct S { char c; int n; int &r; short a[3]; };
  static_assert(__builtin_offsetof(S, c) == 0);
  static_assert(__builtin_offsetof(S, n) == 4);
  static_assert(__builtin_offsetof(S, r) == 8);
  static_assert(__builtin_offsetof(S, a) == 16);

  union U { char c; long l; };
  static_assert(__builtin_offsetof(U, l) == 0);

  // classes that are not standard-layout: a class with a base, a polymorphic
  // class and a class with a virtual base.
  struct B { int x; };
  struct D : B { char pad; long z; };
  static_assert(__builtin_offsetof(D, pad) == 4);
  static_assert(__builtin_offsetof(D, z) == 8);
  struct V { virtual ~V(); int v; };
  static_assert(__builtin_offsetof(V, v) == 8);
  struct VB : virtual B { int k; };
  static_assert(__builtin_offsetof(VB, k) == 8);

  struct __attribute__((packed)) P { char c; int n; };
  static_assert(__builtin_offsetof(P, n) == 1);
}}.

(** The assertion [e] has the form <<offsetof(cls, f) == n>>, and [offset_of]
    gives [n]. *)
Definition offset_ok (σ : genv) (e : Expr) : bool :=
  match e with
  | Ebinop Beq (Eoffsetof (Tnamed cls) f _) (Ecast (Cintegral _) (Eint n _)) _ =>
      bool_decide (offset_of σ cls (Nid f) = Some n)
  | _ => false
  end.

Example offsets_ok :
  List.map (fun a => offset_ok (Build_genv source bitsize.W64) a.(sa_condition)) source.(asserts) = replicate 10 true.
Proof. vm_compute. reflexivity. Qed.

Section rule.
  Context `{Σ : cpp_logic} {σ : genv} `{MOD : source ⊧ σ} (ρ : region).

  (** <<offsetof(S, n)>> is 4. *)
  Lemma wp_offsetof_S_n Q :
    has_type_prop (Vint 4) Tulong ->
    Q (Vint 4) FreeTemps.id |-- wp_operand source ρ (Eoffsetof (Tnamed "S") "n" Tulong) Q.
  Proof using MOD.
    iIntros (?) "Q". iApply wp_operand_offsetof. iExists 4. iFrame "Q". iPureIntro.
    split; last done. rewrite /offset_of.
    by erewrite glob_def_genv_compat_struct; last by vm_compute.
  Qed.
End rule.
