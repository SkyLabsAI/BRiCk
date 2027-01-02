Require Import stdpp.fin_maps.
Require Import skylabs.prelude.base.
Require Import skylabs.prelude.avl.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.mcore.
Require skylabs.lang.cpp.syntax.mangle.
Require Import test.test_cpp (source).

Example kept : source.(dropped_symbols) = [].
Proof. vm_compute. reflexivity. Qed.

Example links : mangle.wrong (mangle.report source) = [].
Proof. vm_compute. reflexivity. Qed.

Definition missing (x : name * tpreinst) : bool :=
  let p := x.2.(tpreinst_name) in
  bool_decide (source.(msymbols) !! p = None /\ source.(mtypes) !! p = None).

Definition partial : list (name * tpreinst) :=
  [ ("Partial<int*>::f(int)", TPreInst "Partial<$T*>::f($T)" [Atype Tint])
  ; ("template <class> Partial<int*>::g<int>(int, $0) -> int",
      TPreInst "template <class> Partial<$T*>::g<$U>($T, $0) -> int" [Atype Tint; Atype Tint])
  ; ("Partial<int*>", TPreInst "Partial<$T*>" [Atype Tint])
  ; ("Pick<int*>", TPreInst
      "Pick<$T*>{template <class T> requires (sizeof(T) == 4) struct Pick<T *> {}}" [Atype Tint])
  ; ("Pick<char*>", TPreInst
      "Pick<$T*>{template <class T> requires (sizeof(T) == 1) struct Pick<T *> {}}" [Atype Tchar])
  ; ("Pick<int*>::f()", TPreInst
      "Pick<$T*>{template <class T> requires (sizeof(T) == 4) struct Pick<T *> {}}::f()" [Atype Tint])
  ; ("Pick<char*>::f()", TPreInst
      "Pick<$T*>{template <class T> requires (sizeof(T) == 1) struct Pick<T *> {}}::f()" [Atype Tchar])
  ; ("pick<int*>", TPreInst
      "pick<$T*>{template <class T> requires (sizeof(T) == 4) int pick}" [Atype Tint])
  ; ("pick<char*>", TPreInst
      "pick<$T*>{template <class T> requires (sizeof(T) == 1) int pick}" [Atype Tchar]) ]%cpp_name.

Example instances :
  List.filter missing (map_to_list source.(minstances)) = [] /\
  List.filter (fun '(n, p) => bool_decide (source.(minstances) !! n ≠ Some p)) partial = [].
Proof. vm_compute. split; reflexivity. Qed.

Definition patterns : list name :=
  [ "template <class> q<$T>($0) -> int{template <class T> int q(T) requires (sizeof(T) == 4)}"
  ; "template <class> q<$T>($0) -> int{template <class T> int q(T) requires (sizeof(T) == 1)}"
  ; "C<$T>::C(){C<T>() requires (sizeof(T) == 4)}"
  ; "C<$T>::C(){C<T>() requires (sizeof(T) == 1)}"
  ; "C<$T>::f(){int f() requires (sizeof(T) == 4)}"
  ; "C<$T>::f(){int f() requires (sizeof(T) == 1)}"
  ; "C<$T>::~C(){~C<T>() requires (sizeof(T) == 4)}"
  ; "C<$T>::~C(){~C<T>() requires (sizeof(T) == 1)}"
  ; "C<$T>::single()"
  ; "template <class> accept<$T>(void(*)($0)) -> void"
  ; "template <class> accept<$T>(void(*)($0)) -> void{template <class T> void accept(void (*)(T) noexcept)}"
  ; "template <class> deduce<$T>($0&) -> auto"
  ; "template <class> deduce<$T>($0&) -> auto{template <class T> decltype(auto) deduce(T &x)}" ]%cpp_name.

Example distinct_patterns :
  List.filter (fun n => bool_decide (source.(msymbols) !! n = None)) patterns = [].
Proof. vm_compute. reflexivity. Qed.

Definition ptr (e : Expr) : name :=
  Nfunction "ptr"%cpp_name (signature.plain [Tnamed (Ninst "X"%cpp_name [Avalue e])]).

Definition ref_arg (e : Expr) : name :=
  Ninst "template <auto&> ref_arg() -> void"%cpp_name [Avalue e].

Definition verifiable : list name :=
  let i := Eglobal "i"%cpp_name Tint in
  [ "template <class> field<Obj>($0&) -> decltype(?){_Z5fieldI3ObjEDtdtfp_1xERT_}"
  ; "template <class> field<Obj>($0&) -> decltype((?)){_Z5fieldI3ObjEDTdtfp_1xERT_}"
  ; ref_arg i
  ; "Conv::operator auto() const"; "Conv::operator auto*()"
  ; "nulls(X<(int*)nullptr>)"; "nulls(X<(char*)nullptr>)"
  ; "nulls(X<(int Obj::*)nullptr>)"; "nulls(X<nullptr>)" ]%cpp_name.

Definition unverifiable : list name :=
  let i := Eglobal "i"%cpp_name Tint in
  [ ptr i
  ; ptr (Ecast (Cnoop (Tptr (Tconst Tint))) i)
  ; ref_arg (Ecast (Cnoop (Tref (Tconst Tint))) i) ].

Example link_status :
  List.filter (fun '(n, li) =>
    match mangle.check_name li n with
    | mangle.Verified => bool_decide (n ∈ unverifiable)
    | mangle.Unverified _ => bool_decide (n ∈ verifiable)
    | mangle.Wrong _ => true
    end) source.(symbol_links) = [].
Proof. vm_compute. reflexivity. Qed.

Definition expected : list name :=
  let i := Eglobal "i"%cpp_name Tint in
  let ref e := Ninst "Ref"%cpp_name [Avalue e] in
  let reference n := Nfunction "reference"%cpp_name (signature.plain [Tnamed n]) in
  verifiable ++ unverifiable ++
  [ reference (Nkeyed (ref i) "_ZTS3RefIL_Z1iEE")
  ; reference (ref (Ecast (Cnoop (Tref (Tconst Tint))) i))
  ; "C<int>::single()"; "C<int>::~C()"
  ; "S::@0::operator()() const"; "S::@0{_ZTSN1SMUlvE_E}::operator()() const"
  ; "extern ""C"" local::L::g()"; "extern ""C"" closure::@0::operator()(int) const"; "f"; "v"
  ; "forward()::L::m()"; "forward()::L::L(forward()::L&&)" ]%cpp_name.

Example distinct_symbols :
  List.filter (fun n => bool_decide (source.(symbols) !! n = None)) expected = [].
Proof. vm_compute. reflexivity. Qed.

Example c_linkage :
  match source.(symbols) !! "g()"%cpp_name with
  | Some (Ofunction fn) => fn.(f_body)
  | _ => None
  end = Some (Impl (Sseq [Sreturn (Some (Ecall
    (Ecast Cfun2ptr (Eglobal "f" (Tfunction (FunctionType Tint [Tint]))))
    [Ecast Cl2r (Eglobal "v" Tint)]))])).
Proof. vm_compute. reflexivity. Qed.

Example structural_keys :
  length (List.filter (fun '(n, _) =>
    match n with
    | Nfunction (Nglobal (Nid id)) (Signature [Tnamed (Nkeyed _ _)] _ _ _) =>
        bool_decide (id = "structural"%pstring)
    | _ => false
    end) (map_to_list source.(symbols))) = 6%nat.
Proof. vm_compute. reflexivity. Qed.

(** A local class has one name, also where only an earlier declaration is visible. *)
Example redeclared :
  (if source.(types) !! "redeclared()::N"%cpp_name is Some (Gstruct _) then true else false) = true /\
  source.(types) !! "redeclared()::N'0"%cpp_name = None.
Proof. vm_compute. split; reflexivity. Qed.

Require Import skylabs.lang.cpp.semantics.link_check.
Require test.unowned_cpp.

(** Clang restarts the closure numbers in each namespace block. *)
Module Unowned.
  Import unowned_cpp (source).
  Definition first : name := "template <class> count<N::[]@1>() -> int".
  Definition second : name := "template <class> count<N::[]@3>() -> int".

  Example kept :
    source.(dropped_symbols) = [] /\ mangle.wrong (mangle.report source) = [] /\
    List.forallb (fun n => if source.(types) !! n is Some (Gstruct _) then true else false)
      ["N::[]@1"; "N::[]@3"]%cpp_name = true /\
    List.forallb (fun n => has_symbol source n && has_symbol source (Nscoped n (Nid "n")))
      [first; second] = true.
  Proof. vm_compute. repeat split. Qed.

  (** Clang gives the two external instances the same symbol. *)
  Example distinct_links :
    List.In (Llink_name_clash "_Z5countIN1NUlvE_EEiv" first second) (link_check [source]).
  Proof. vm_compute. intuition congruence. Qed.

  Example internal_links :
    let internal := ["template <class> local<Blocks::[]@0>() -> int";
                     "template <class> local<Blocks::[]@1>() -> int"]%cpp_name in
    List.forallb (has_symbol source) internal = true /\
    List.existsb (fun e => match e with
      | Llink_name_clash _ n m => bool_decide (n ∈ internal \/ m ∈ internal)
      | _ => false
      end) (link_check [source]) = false.
  Proof. vm_compute. repeat split. Qed.

  Example nested_loss :
    has_symbol source "nested(Tag<N::[]@1>, void (*)()){_Z6nested3TagIN1NUlvE_EEPDoFvvE}" = true.
  Proof. vm_compute. reflexivity. Qed.

  (** The pattern belongs to the class. The instance belongs to the method. *)
  Example member_defaults :
    let call n := Nfunction (Nscoped n (Nop OOCall)) (signature.qual function_qualifiers.Nc []) in
    List.forallb (fun '(i, p) =>
      has_symbol source (call i) &&
      bool_decide (is_Some (source.(mtypes) !! p)) &&
      bool_decide (is_Some (source.(msymbols) !! call p)) &&
      bool_decide (source.(minstances) !! call i = Some (TPreInst (call p) [Atype Tint])))
      [("S<int>::f(int)::@0", "S<$T>::@1"); ("S<int>::g(int)::@0", "S<$T>::@2");
       ("S<int>::S(int)::@0", "S<$T>::@3")]%cpp_name = true /\
    List.existsb (fun p => has_unsupportedN p.1) (map_to_list source.(msymbols)) = false.
  Proof. vm_compute. repeat split. Qed.
End Unowned.
