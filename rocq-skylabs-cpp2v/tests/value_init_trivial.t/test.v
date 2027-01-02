From stdpp Require Import fin_maps.
Require Import skylabs.lang.cpp.syntax.

Require test.test_cpp.

#[local] Open Scope pstring_scope.

(** The initializer of the first variable that the function [f] declares. *)
Definition first_init (f : obj_name) : option Expr :=
  match test_cpp.source.(symbols) !! f with
  | Some (Ofunction {| f_body := Some (Impl (Sseq (Sdecl (Dvar _ _ init :: _) :: _))) |}) => init
  | _ => None
  end.

(** The initializers of the members in the constructor [c]. *)
Definition ctor_inits (c : obj_name) : list Expr :=
  match test_cpp.source.(symbols) !! c with
  | Some (Oconstructor {| c_body := Some (UserDefined (inits, _)) |}) => init_init <$> inits
  | _ => nil
  end.

(** The zero-initialization is printed. *)
Eval vm_compute in first_init "plain()".
Eval vm_compute in first_init "bases()".
Eval vm_compute in first_init "a_union()".
Eval vm_compute in first_init "mixed()".
Eval vm_compute in first_init "arrays()".
Eval vm_compute in first_init "anon_union()".
Eval vm_compute in first_init "const_base()".
Eval vm_compute in first_init "a_const()".
Eval vm_compute in first_init "a_new()".
Eval vm_compute in first_init "new_array()".
Eval vm_compute in first_init "temporary()".
Eval vm_compute in ctor_inits "Holder::Holder()".
Eval vm_compute in first_init "new_dynamic(unsigned long)".
Eval vm_compute in first_init "new_dynamic2(unsigned long)".
Eval vm_compute in ctor_inits "ExplicitBase::ExplicitBase()".
Eval vm_compute in ctor_inits "ExplicitVirtualBase::ExplicitVirtualBase()".
Eval vm_compute in first_init "template <class> in_template<int>() -> int".
Eval vm_compute in first_init "forward_enum()".
Eval vm_compute in first_init "redecl_enum()".
Eval vm_compute in first_init "underlying()".
Eval vm_compute in first_init "floats()".
Eval vm_compute in first_init "anon_first()".
Eval vm_compute in first_init "packed_union()".

(** The constructor call stays. *)
Eval vm_compute in first_init "member_pointer()".
Eval vm_compute in first_init "bit_fields()".
Eval vm_compute in first_init "a_volatile()".
Eval vm_compute in first_init "trivial_abi()".
Eval vm_compute in first_init "packed_class()".
Eval vm_compute in first_init "long_double()".
Eval vm_compute in first_init "attributed()".
Eval vm_compute in first_init "attributed_array()".
Eval vm_compute in first_init "attr_enum()".
Eval vm_compute in first_init "attr_underlying()".
Eval vm_compute in first_init "type_of()".
Eval vm_compute in first_init "const_array()".
Eval vm_compute in first_init "under_enum()".
Eval vm_compute in first_init "under()".
Eval vm_compute in first_init "under_array()".
Eval vm_compute in first_init "placeholder()".
Eval vm_compute in ctor_inits "Delegate::Delegate(int)".
Eval vm_compute in first_init "empty()".
Eval vm_compute in first_init "non_aggregate()".
Eval vm_compute in first_init "non_aggregate_member()".
Eval vm_compute in first_init "defaulted()".
Eval vm_compute in first_init "braces()".
Eval vm_compute in first_init "default_member()".
Eval vm_compute in first_init "a_virtual()".
Eval vm_compute in first_init "non_trivial_member()".
Eval vm_compute in first_init "user_provided()".
Eval vm_compute in first_init "default_init()".
