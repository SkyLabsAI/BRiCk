Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.templates.
Require Import skylabs.lang.cpp.mparser (Nlocal).

Require Import test_17_cpp_templates.

Definition lookup_function (n : name) : option Func :=
  match templates.(msymbols) !! n with
  | Some template =>
    match template.(template_value) with
    | Ofunction f => Some f
    | _ => None
    end
  | None => None
  end.

Definition lookup_body (n : name) : option Stmt :=
  match lookup_function n with
  | Some f =>
    match f.(f_body) with
    | Some (Impl s) => Some s
    | _ => None
    end
  | None => None
  end.

Definition known : type := Tnamed (Nglobal (Nid "Known")).
Definition known_ptr : type := Tptr known.

Definition paren_member_call_name : name :=
  "template <class> paren_member_call<$T>(Known*) -> int"%cpp_name.

Definition cast_member_call_name : name :=
  "template <class> cast_member_call<$T>(Known*) -> int"%cpp_name.

Definition pseudo_destructor_name : name :=
  "template <class> pseudo_destructor<$T>($0*) -> void"%cpp_name.

Definition unresolved_member_name : name :=
  "template <class> unresolved_member<$T>($0) -> int"%cpp_name.

Definition unresolved_conversion_name : name :=
  "template <class> unresolved_conversion<$T>($0) -> int"%cpp_name.

Definition scope_value_name : name :=
  "template <class> scope_value<$T>() -> int"%cpp_name.

Definition scope_call_name : name :=
  "template <class> scope_call<$T>() -> int"%cpp_name.

Definition scope_template_call_name : name :=
  "template <class> scope_template_call<$T>() -> int"%cpp_name.

Definition auto_function_name (nm arg : ident) (params : list type) : name :=
  Ninst (Nfunction (Nglobal (Nid nm))
           (Signature params Ar_Definite function_qualifiers.N (SigTemplate (Some Tauto) [Ktype])))
        [Atype (Tparam arg)].

Definition paren_call_name : name :=
  auto_function_name "paren_call" "F" [Tparam "0"].

Definition member_value_name : name :=
  auto_function_name "member_value" "T" [Tparam "0"].

Definition arrow_member_value_name : name :=
  auto_function_name "arrow_member_value" "T" [Tptr (Tparam "0")].

Definition member_template_call_name : name :=
  auto_function_name "member_template_call" "T" [Tparam "0"].

Definition adl_call_name : name :=
  auto_function_name "adl_call" "T" [Tparam "0"].

Definition unary_plus_name : name :=
  auto_function_name "unary_plus" "T" [Tparam "0"].

Definition binary_plus_name : name :=
  auto_function_name "binary_plus" "T" [Tparam "0"; Tparam "0"].

Definition subscript_name : name :=
  auto_function_name "subscript" "T" [Tparam "0"].

Definition pointer_to_member_name : name :=
  auto_function_name "pointer_to_member" "T" [Tparam "0"; Tmember_pointer (Tparam "0") Tint].

Example paren_member_call_body :
  lookup_body paren_member_call_name =
  Some (Sseq [
    Sreturn
      (Some (Emember_call true
        (inl ("Known::member()"%cpp_name,
              Direct,
              "int()"%cpp_type))
        (Ecast Cl2r (Evar "p" known_ptr)) []))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example cast_member_call_body :
  lookup_body cast_member_call_name =
  Some (Sseq [
    Sreturn (Some
      (Emember_call true
        (inl ("Known::operator int()"%cpp_name,
              Direct,
              "int()"%cpp_type))
        (Ecast Cl2r (Evar "p" known_ptr)) []))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example pseudo_destructor_body :
  exists tm,
    (* Backwards compatibility for clang 18
       = (Ecast Cl2r (Evar "p" (Tptr (Tparam "T")))) *)
  lookup_body pseudo_destructor_name =
  Some (Sseq [
    Sexpr
      (Epseudo_destructor true (Tparam "T") tm)
  ]).
Proof. vm_compute. eexists; reflexivity. Qed.

Example unresolved_member_body :
  lookup_body unresolved_member_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_call
        (Ndependent
          (Tresult_member (Tparam "T") (Nlocal (Nid "member")))) []))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example unresolved_conversion_body :
  lookup_body unresolved_conversion_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_call
        (Ndependent
          (Tresult_member (Tparam "T")
            (Nlocal Nop_conv))) []))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example paren_call_body :
  lookup_body paren_call_name =
  Some (Sseq [
    Sreturn (Some (Eunresolved_call (Nlocal (Nid "f")) []))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example scope_value_body :
  lookup_body scope_value_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_global (Nscoped (Ndependent (Tparam "T")) (Nid "value"))))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example scope_call_body :
  lookup_body scope_call_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_call
        (Nscoped (Ndependent (Tparam "T")) (Nid "func")) []))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example scope_template_call_body :
  lookup_body scope_template_call_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_call
        (Ninst (Nscoped (Ndependent (Tparam "T")) (Nid "func"))
          [Atype Tint]) []))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example member_value_body :
  lookup_body member_value_name =
  Some (Sseq [
    Sreturn (Some
      (core.Eunresolved_member
        (Evar "p" (Tparam "T")) (Nlocal (Nid "value"))))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example arrow_member_value_body :
  exists tm, (* clang18 compat : (Ecast Cl2r (Evar "p" (Tptr (Tparam "T")))) *)
  lookup_body arrow_member_value_name =
  Some (Sseq [
    Sreturn (Some
      (core.Eunresolved_member
        (Eunresolved_unop Rarrow tm)
        (Nlocal (Nid "value"))))
  ]).
Proof. vm_compute. eexists; reflexivity. Qed.

Example member_template_call_body :
  lookup_body member_template_call_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_call
        (Ndependent
          (Tresult_member (Tparam "T")
            (Ninst (Nlocal (Nid "func")) [Atype Tint]))) []))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example adl_call_body :
  lookup_body adl_call_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_call
        (Nlocal (Nid "adl_target")) [Evar "p" (Tparam "T")]))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example unary_plus_body :
  lookup_body unary_plus_name =
  Some (Sseq [
    Sreturn (Some (Eunresolved_unop (Runop Uplus) (Evar "p" (Tparam "T"))))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example binary_plus_body :
  lookup_body binary_plus_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_binop (Rbinop Badd)
        (Evar "a" (Tparam "T"))
        (Evar "b" (Tparam "T"))))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example subscript_body :
  lookup_body subscript_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_binop Rsubscript (Evar "p" (Tparam "T")) (Eint 0%Z Tint)))
  ]).
Proof. vm_compute. reflexivity. Qed.

Example pointer_to_member_body :
  lookup_body pointer_to_member_name =
  Some (Sseq [
    Sreturn (Some
      (Eunresolved_binop (Rbinop Bdotp)
        (Evar "obj" (Tparam "T"))
        (Evar "member" (Tmember_pointer (Tparam "T") Tint))))
  ]).
Proof. vm_compute. reflexivity. Qed.
