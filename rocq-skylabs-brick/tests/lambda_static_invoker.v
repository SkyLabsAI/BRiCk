Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.syntax.typed.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

(** The conversion of a lambda without captures to a function pointer returns
    a pointer to the static invoker [__invoke] of the closure type, if the call
    operator is not <<static>>. A call of
    the invoker "has the same effect as invoking the closure type's function
    call operator on a default-constructed instance of the closure type"
    (<https://eel.is/c++draft/expr.prim.lambda.closure#11>).

    Clang's AST gives the invoker an empty body. cpp2v prints a call of the
    function call operator on an [Elambda] without captures. An empty body
    would say that a call through the function pointer does nothing, or, for a
    lambda with a result, that it ends without a <<return>>. *)
cpp.prog source flags "-std=c++20" prog cpp:{{
  struct S { int x; };
  using by_ref = void(int&);
  using by_value = int(int);
  using by_long = int(long);
  using by_class = int(S);

  int ref_callback() {
    by_ref* invoke = [](int& n) { n += 4; };
    int n = 3;
    invoke(n);
    return n;
  }

  int value_callback() {
    by_value* invoke = [](int n) { return n + 1; };
    return invoke(9);
  }

  int generic_callback() {
    auto closure = [](auto n) -> int { return int(sizeof(n)) + int(n); };
    by_value* invoke_int = closure;
    by_long* invoke_long = closure;
    return 10 * invoke_int(3) + invoke_long(3);
  }

  int class_callback() {
    by_class* invoke = [](S s) { return s.x; };
    return invoke(S{1});
  }

  // The direct call and the invoker use two specializations of the call
  // operator that have the same name in BRiCk. The body of the invoker is
  // unsupported, so only the first one is in the translation unit.
  int direct_and_class() {
    auto closure = [](auto p, S) -> int { return noexcept(p()); };
    int (*invoke)(void (*)(), S) = closure;
    return closure((void (*)() noexcept)nullptr, S{1});
  }
}}.

#[local] Open Scope pstring_scope.

Definition is_invoker (n : name) : bool :=
  match n with
  | Nscoped _ (Nfunction _ f _)
  | Ninst (Nscoped _ (Nfunction _ f _)) _ => bool_decide (f = "__invoke")
  | _ => false
  end.

(** A static member function is an [Ofunction]. *)
Definition invokers : list (obj_name * option FunctionBody) :=
  List.flat_map (fun '(n, o) =>
    match o with
    | Ofunction f => if is_invoker n then [(n, f.(f_body))] else []
    | _ => []
    end) (map_to_list source.(symbols)).

(** The program has six invokers: two of them for the lambda of
    [generic_callback], and one for the generic lambda of [direct_and_class]. *)
Goal length invokers = 6%nat.
Proof. by vm_compute. Qed.

(** No invoker has an empty body. *)
Goal List.filter (fun '(_, b) =>
       if b is Some (Impl (Sseq [])) then true else false) invokers = [].
Proof. by vm_compute. Qed.

(** An invoker passes on a reference parameter as it is and reads a scalar
    parameter. The invoker of a generic lambda calls the specialization of
    the call operator template with its own template arguments. cpp2v cannot
    pass on a parameter of class type: the body is [Sunsupported]. *)
Eval vm_compute in invokers.

(** The specializations of the call operator of the generic lambda are in the
    translation unit, with their bodies. *)
Definition defined_method (n : name) : bool :=
  match source.(symbols) !! n with
  | Some (Omethod m) => if m.(m_body) is Some (UserDefined _) then true else false
  | _ => false
  end.

Goal List.filter (fun n => negb (defined_method n))
       (List.flat_map (fun '(_, b) =>
          match b with
          | Some (Impl (Sseq [Sreturn (Some (Eandclean
              (Eoperator_call OOCall (operator_impl.MFunc f Direct _) _)))]))
          | Some (Impl (Sseq [Sexpr (Eandclean
              (Eoperator_call OOCall (operator_impl.MFunc f Direct _) _))])) => [f]
          | _ => []
          end) invokers) = [].
Proof. by vm_compute. Qed.

(** No symbol is lost: an unsupported invoker does not bring a specialization
    of the call operator into the translation unit (see [direct_and_class]). *)
Goal source.(dropped_symbols) = [].
Proof. by vm_compute. Qed.

(** The printed bodies pass the type checker. *)
Goal decltype.check_tu source = trace.Success tt.
Proof. by vm_compute. Qed.
