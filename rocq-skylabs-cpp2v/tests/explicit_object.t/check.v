Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.semantics.link_check.
Require test.test_cpp test.implicit_cpp test.explicit_cpp.

Set Default Goal Selector "!".

Definition tu := test_cpp.source.

(** The type of the symbol [n], if it is an ordinary function. *)
Definition function_type (n : obj_name) : option type :=
  match tu.(symbols) !! n with
  | Some (Ofunction _ as f) => Some (type_of_value f)
  | _ => None
  end.

Example types :
  List.map function_type
    ["C::by_ref(this C&, int)"; "C::by_const_ref(this const C&)";
     "C::by_rvalue_ref(this C&&)"; "C::by_value(this C, int)";
     "C::unnamed(this const C&)"; "C::converted(this int)";
     "C::operator+(this const C&, int)"; "C::operator()(this C, int, int)";
     "C::operator=(this C&, const C&)";
     "C::two(this const C&)"; "C::member<C>(this C&)"; "C::member<D>(this D&)";
     "C::operator int(this const C&)"; "C::operator long(this C)"]%cpp_name =
  List.map Some
    ["int(C&, int)"; "int(const C&)";
     "int(C&&)"; "int(C, int)";
     "int(const C&)"; "int(int)";
     "int(const C&, int)"; "int(C, int, int)";
     "C&(C&, const C&)";
     "int(const C&)"; "int&(C&)"; "int&(D&)";
     "int(const C&)"; "long(C)"]%cpp_type.
Proof. vm_compute. reflexivity. Qed.

(** [C::two(int)] has a <<this>>. *)
Example implicit :
  type_of_value <$> tu.(symbols) !! "C::two(int)"%cpp_name = Some "int(C*, int)"%cpp_type.
Proof. vm_compute. reflexivity. Qed.

(** These functions differ only in the parameter with <<this>>, so the names are
    different only because of it. *)
Example same_types :
  List.map (fun n => type_of_value <$> tu.(symbols) !! n)
    ["C::one(C)"; "C::one(this C)";
     "C::other(C)"; "C::other(this C)";
     "C::operator char(this C&)"; "C::operator char(this const C&)"]%cpp_name =
  List.map Some
    ["bool(C*, C)"; "bool(C)";
     "bool(C)"; "bool(C)";
     "char(C&)"; "char(const C&)"]%cpp_type.
Proof. vm_compute. reflexivity. Qed.

Example nothing_dropped : tu.(dropped_symbols) = [].
Proof. vm_compute. reflexivity. Qed.

(** The two units use different functions. *)
Example two_units : link_check [implicit_cpp.source; explicit_cpp.source] = [].
Proof. vm_compute. reflexivity. Qed.

(** The bodies of the call operators of the lambdas. A capture is a member of the
    object parameter, after a cast to the closure type if the object has a class
    derived from it. *)
Definition bodies : list (name * Stmt) :=
  List.flat_map (fun '(n, o) =>
    match n, o with
    | Ninst (Nscoped _ (Nop _ OOCall _)) _, Ofunction f =>
        if f.(f_body) is Some (Impl body) then [(n, body)] else []
    | _, _ => []
    end) (NM.elements tu.(symbols)).
Eval vm_compute in bodies.
