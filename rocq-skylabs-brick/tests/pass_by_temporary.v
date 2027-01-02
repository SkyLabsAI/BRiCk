(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** * The constructor that copies a class through a temporary

[s_pass_by_temporary] names an eligible trivial constructor
([class.temporary]/3), and the translation unit declares that constructor. For
some other classes that GCC copies, it names a constructor without a body. *)

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu -Wno-defaulted-function-deleted" prog cpp:{{
// The constraint of the move constructor does not hold for [false].
template<bool Enabled>
struct Constrained {
  int n;
  Constrained() : n(1) {}
  Constrained(Constrained &&) requires Enabled = default;
  Constrained(const Constrained &) = default;
};
Constrained<false> make_copy() { return {}; }
Constrained<true> make_move() { return {}; }

// The implicit copy constructor is deprecated, but valid.
struct Assign {
  int n;
  Assign &operator=(const Assign &) = default;
};
Assign make_assign() { return {1}; }

// The name of a constructor does not have the alignment of a typedef.
struct Over;
typedef Over OverAlias __attribute__((aligned(8)));
struct Over {
  int n;
  Over() = default;
  Over(const OverAlias &) = default;
};
Over make_over() { return Over{}; }

// cpp2v does not support a reference to an under-aligned type as a parameter,
// so the translation unit does not have the constructor.
struct Under;
typedef Under UnderAlias __attribute__((aligned(1)));
struct Under {
  int n;
  Under() = default;
  Under(const UnderAlias &) = default;
};
Under make_under() { return Under{}; }

struct DeletedDtor { int n; ~DeletedDtor() = delete; };

// cpp2v does not support the copy of this union, so the constructor has no
// body.
struct Const { const int n; };
union ConstUnion { Const m; };
ConstUnion make_const_union() { return {{1}}; }

// The two copy constructors have different keys. Only the defaulted one is eligible.
// [std::expected] of libstdc++ has this shape.
template<bool Enabled>
struct Twin {
  int n;
  Twin() : n(1) {}
  Twin(const Twin &) = default;
  Twin(const Twin &) requires Enabled {}
};
Twin<false> make_twin() { return {}; }

// The more constrained move constructor is eligible for [true].
template<bool Enabled>
struct TwinMove {
  int n;
  TwinMove() : n(1) {}
  TwinMove(TwinMove &&) {}
  TwinMove(TwinMove &&) requires Enabled = default;
};
TwinMove<true> make_twin_move() { return {}; }

// GCC copies the classes from here to [CopyTemplate] (SkyLabsAI/BRiCk#822).
// No copy or move constructor is eligible.
template<bool Enabled>
struct Ineligible {
  int n;
  Ineligible() : n(1) {}
  Ineligible(const Ineligible &) requires Enabled;
};
Ineligible<false> make_ineligible() { return {}; }
template<bool Enabled>
struct IneligibleDefault {
  int n;
  IneligibleDefault() : n(1) {}
  IneligibleDefault(const IneligibleDefault &) requires Enabled = default;
};
IneligibleDefault<false> make_ineligible_default() { return {}; }

// The implicit copy and move constructors are deleted, because of a base or a
// member.
struct NC { NC() {} NC(const NC &) = delete; };
struct BaseNC : NC { };
struct MemberNC { NC m[2]; };
struct Nested { BaseNC m; };
struct Dtor0 : NC { ~Dtor0() = default; };
struct MoveAssign { MoveAssign() {} MoveAssign &operator=(MoveAssign &&) = default; };
struct BaseMoveAssign : MoveAssign { };
class Private { Private(const Private &) = default; public: Private() {} };
struct MemberPrivate { Private m; };
struct BaseIneligible : Ineligible<false> { };
struct AnonUnion { union { int n; NC m; }; AnonUnion() : n(0) {} };
struct Int { int n; };
struct Volatile { volatile Int m; };
BaseNC make_base_nc() { return {}; }

// The implicit move constructor is not trivial, because it calls the template.
struct MoveTemplate {
  int n;
  MoveTemplate() : n(1) {}
  MoveTemplate(const MoveTemplate &) = default;
  template<class T> MoveTemplate(T &&) : n(2) {}
};
struct MemberTemplate { MoveTemplate m; };
MemberTemplate make_member_template() { return {}; }
// The implicit copy and move constructors call the template.
struct CopyTemplate { volatile MoveTemplate m; };

// No temporary copy.
struct NoCopy { int n; NoCopy(NoCopy &&) = delete; };
template<bool Enabled>
struct IneligibleVirtual {
  IneligibleVirtual() {}
  IneligibleVirtual(const IneligibleVirtual &) requires Enabled;
  virtual void f() {}
};
IneligibleVirtual<false> make_ineligible_virtual() { return {}; }
struct DefaultedNC : NC { DefaultedNC(const DefaultedNC &) = default; };
struct DeletedNC : NC { DeletedNC(DeletedNC &&) = delete; };
struct VirtualNC : NC { virtual void f() {} };
struct DtorNC : NC { ~DtorNC(); };
struct NonTrivial { int n; NonTrivial(const NonTrivial &); };
struct Member { NonTrivial m; };
struct Dtor { int n; ~Dtor(); };

// Clang passes these classes in registers, although their destructors are not
// trivial.
struct [[clang::trivial_abi]] A { int n; ~A(); };
struct HasA { A a; };
struct DerivedA : A { };
struct HasABits { A a; unsigned b : 1; };
}}.

(** The constructor, and its status in the translation unit. *)
Variant status : Set := Missing | NoBody | HasBody.
Definition copy_ctor (cls : name) : temp_copy * status :=
  let c := temp_copy_ctor source (Tnamed cls) in
  ( c
  , if c is TempCopy ctor then
      match source.(symbols) !! ctor with
      | Some (Oconstructor f) => if f.(c_body) is Some _ then HasBody else NoBody
      | _ => Missing
      end
    else Missing ).

Definition inst (n : name) (b : Z) : name := Ninst n [Avalue (Eint b Tbool)].
Definition copy_of (cls : name) : temp_copy :=
  TempCopy (core.Nfunction (Nscoped cls Nctor) (signature.plain [Tref (Tconst (Tnamed cls))])).
Definition move_of (cls : name) : temp_copy :=
  TempCopy (core.Nfunction (Nscoped cls Nctor) (signature.plain [Trv_ref (Tnamed cls)])).

Example constrained_ctors :
  copy_ctor <$> [inst "Constrained" 0; inst "Constrained" 1]%cpp_name =
  [ (copy_of (inst "Constrained" 0), HasBody)
  ; (move_of (inst "Constrained" 1), HasBody) ]%cpp_name.
Proof. vm_compute. reflexivity. Qed.

Example constrained_move :
  copy_ctor "TwinMove<1b>" =
  (TempCopy "TwinMove<1b>::TwinMove(TwinMove<1b>&&){_ZN8TwinMoveILb1EEC1EOS0_QT_}", HasBody).
Proof. vm_compute. reflexivity. Qed.

Example eligible_ctors :
  copy_ctor <$> ["Assign"; "Over"; "DeletedDtor"; "ConstUnion"; inst "Twin" 0]%cpp_name =
  [ (copy_of "Assign", HasBody)
  ; (copy_of "Over", HasBody)
  ; (copy_of "DeletedDtor", HasBody)
  ; (move_of "ConstUnion", NoBody)
  ; (TempCopy "Twin<0b>::Twin(const Twin<0b>&){_ZN4TwinILb0EEC1ERKS0_}", HasBody) ]%cpp_name.
Proof. vm_compute. reflexivity. Qed.

(** The translation unit has no body for the constructors of the next three tests,
so a proof cannot copy the classes. *)
Example refused_ctor :
  copy_ctor "Under" = (copy_of "Under", Missing).
Proof. vm_compute. reflexivity. Qed.

Example ineligible_ctors :
  copy_ctor <$> [inst "Ineligible" 0; inst "IneligibleDefault" 0]%cpp_name =
  [ (copy_of (inst "Ineligible" 0), Missing)
  ; (copy_of (inst "IneligibleDefault" 0), Missing) ]%cpp_name.
Proof. vm_compute. reflexivity. Qed.

Example deleted_ctors :
  let classes := ["BaseNC"; "MemberNC"; "Nested"; "Dtor0"; "BaseMoveAssign"; "MemberPrivate";
                  "BaseIneligible"; "AnonUnion"; "Volatile"]%cpp_name in
  copy_ctor <$> classes = (fun n => (copy_of n, Missing)) <$> classes.
Proof. vm_compute. reflexivity. Qed.

(** GCC copies the bytes, as the trivial copy constructor does. *)
Example move_not_trivial :
  copy_ctor "MemberTemplate" = (copy_of "MemberTemplate", HasBody).
Proof. vm_compute. reflexivity. Qed.

Example copy_not_trivial_unsupported :
  source.(types) !! "CopyTemplate"%cpp_name =
  Some (Gunsupported "classes that GCC copies without a trivial constructor are not supported").
Proof. vm_compute. reflexivity. Qed.

Example no_temporary :
  temp_copy_ctor source <$> (Tnamed <$> ["NoCopy"; "NonTrivial"; "Member"; "Dtor";
                                       "DefaultedNC"; "DeletedNC"; "VirtualNC"; "DtorNC";
                                       inst "IneligibleVirtual" 0]%cpp_name) =
  replicate 9 NoTempCopy.
Proof. vm_compute. reflexivity. Qed.

Example trivial_abi_subobject_unsupported :
  (fun n => source.(types) !! n) <$> ["HasA"; "DerivedA"; "HasABits"]%cpp_name =
  let u := Some (Gunsupported "classes with a trivial_abi subobject are not supported") in
  [u; u; u].
Proof. vm_compute. reflexivity. Qed.
