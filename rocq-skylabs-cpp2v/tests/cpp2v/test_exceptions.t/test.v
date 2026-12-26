Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require test.test_cpp.

Definition body_of (n : name) : option Stmt :=
  match test_cpp.source.(symbols) !! n with
  | Some (Ofunction f) =>
      match f.(f_body) with Some (Impl s) => Some s | _ => None end
  | Some (Omethod m) =>
      match m.(m_body) with Some (UserDefined s) => Some s | _ => None end
  | Some (Oconstructor c) =>
      match c.(c_body) with Some (UserDefined b) => Some b.2 | _ => None end
  | Some (Odestructor d) =>
      match d.(d_body) with Some (UserDefined s) => Some s | _ => None end
  | _ => None
  end.

Definition ctor_inits (n : name) : option (list Initializer) :=
  match test_cpp.source.(symbols) !! n with
  | Some (Oconstructor c) =>
      match c.(c_body) with Some (UserDefined b) => Some b.1 | _ => None end
  | _ => None
  end.

(** * The try-block prints as a block without [try] does

    [strip s] is [s] with each [Stry] replaced by its try-block, in the
    statements that this test uses. A [try] function is then equal to its
    twin without [try]. [is_Some] rules out two missing symbols that compare
    equal. *)
Fixpoint strip (s : Stmt) : Stmt :=
  match s with
  | Sseq ss => Sseq (List.map strip ss)
  | Sfor i d t inc b => Sfor i d t inc (strip b)
  | Stry _ b _ => strip b
  | _ => s
  end.

Definition strips_to (n_try n_ref : name) : Prop :=
  is_Some (body_of n_try) /\ strip <$> body_of n_try = body_of n_ref.

#[local] Ltac check := split; [eexists; vm_compute; reflexivity | vm_compute; reflexivity].

Example catch_all : strips_to "try_add_one(int)" "ref_add_one(int)".
Proof. check. Qed.

Example typed_handlers :
  strips_to "try_typed_handlers(int)" "ref_typed_handlers(int)".
Proof. check. Qed.

Example nested : strips_to "try_nested(int)" "ref_nested(int)".
Proof. check. Qed.

Example control_flow :
  strips_to "try_control_flow(int)" "ref_control_flow(int)".
Proof. check. Qed.

Example function_block :
  strips_to "try_function_block(int)" "ref_function_block(int)".
Proof. check. Qed.

(** The function-try-block of a constructor does not contain the member
    initializers. *)
Example ctor_function_block :
  strips_to "S::S(int)" "S::S(int, long)" /\
  is_Some (ctor_inits "S::S(int)") /\
  ctor_inits "S::S(int)" = ctor_inits "S::S(int, long)".
Proof. split; [check|check]. Qed.

(** * The handlers *)

(** A named handler, a handler without a name, and a catch-all. *)
Eval vm_compute in body_of "try_typed_handlers(int)".

(** Nested [try] statements, in the try-block and in a handler. *)
Eval vm_compute in body_of "try_nested(int)".

(** References: [d] and [e] have a reference type and no initializer. *)
Eval vm_compute in body_of "reference_handlers()".

(** Copies: the initializer of [e] calls the copy constructor of [E] on
    [Eopaque_ref 0], the exception object. The copy constructor of [T] is
    trivial: Clang's AST has no initializer, and cpp2v builds it. *)
Eval vm_compute in body_of "value_handlers()".

(** * Function-try-blocks: [Stry true] *)
Eval vm_compute in body_of "try_function_block(int)".
Eval vm_compute in body_of "S::S(int)".
Eval vm_compute in body_of "S::~S()".
Eval vm_compute in body_of "S::get()".
(** [Stry true] is the first statement of [main]: [return 0] follows it. *)
Eval vm_compute in body_of "main()".

(** * [throw]

    [try_throw] and its twin differ: <<throw x>> moves from the parameter
    [x] (the cast to <<int&&>>) only outside a try-block
    (<https://eel.is/c++draft/expr.prim.id.unqual#15>). *)
Eval vm_compute in body_of "try_throw(int)".
Eval vm_compute in body_of "ref_throw(int)".
Eval vm_compute in body_of "throw_int(int)".
Eval vm_compute in body_of "throw_prvalue()".
(** [Some "e"]: the move from [e] can be elided. *)
Eval vm_compute in body_of "throw_local()".
Eval vm_compute in body_of "throw_param(E)".
Eval vm_compute in body_of "throw_outside_try()".
Eval vm_compute in body_of "throw_trivial()".
Eval vm_compute in body_of "throw_string()".
Eval vm_compute in body_of "throw_cond(int)".
Eval vm_compute in body_of "rethrow()".

(** * The deallocation function of a new-expression: the last argument *)
Eval vm_compute in body_of "new_usual()".
Eval vm_compute in body_of "new_placement()".

(** * Verdicts

    A function with [throw] has the verdict "unsupported". A function with
    [try] and without [throw] is "partial": the rule [wp_try] uses its
    try-block only. The twin without [try] is supported. *)
Eval vm_compute in
  List.map (fun e => (report.input e, report.status e, report.unsupported e, report.partial e))
    (report.run test_cpp.source
       [ "try_add_one(int)"; "ref_add_one(int)"; "try_function_block(int)"
       ; "S::S(int)"; "S::S(int, long)"; "throw_int(int)"; "rethrow()"
       ; "value_handlers()" ]%pstring).
