(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * A runner for the complete machine

Claude (an AI model of Anthropic) wrote this file.

[run_unit tu fuel names] loads the translation unit [tu], initializes its
objects with static storage duration, and calls each function of [names]
(a function without parameters). The result of a call is a [report]. The
runner is for tests that compare the machine with a C++ compiler; the test
tool ([tests/opsem_runner]) extracts it to OCaml.

A run is a sequence of steps of [xstep] ([step.v]) with a bound on their
number ([fuel]).

Limits:

- The order of the initialization of the objects with static storage
  duration is the order of their names. The AST does not have the order of
  the program ([initializer] is empty).
- The destructors of these objects do not run.
- One evaluation order ([xstep]).
- The limits of the memory ([mem.v]) and of the primitive operations
  ([prim.v]). *)

Require Import Stdlib.FSets.FMapPositive.

Require Import skylabs.lang.cpp.logic.
Require skylabs.lang.cpp.syntax.name_notation.printer.
Require Import skylabs.lang.cpp.model.opsem.machine.
Require Import skylabs.lang.cpp.model.opsem.exec.prim.
Require Import skylabs.lang.cpp.model.opsem.exec.mem.
Require Import skylabs.lang.cpp.model.opsem.exec.tags.
Require Import skylabs.lang.cpp.model.opsem.exec.step.

#[local] Open Scope pstring_scope.
#[local] Open Scope xres_scope.
#[local] Existing Instance xmem_mem.

(** The result of a run. *)
Variant outcome : Type :=
| ODone (c : cfg) (s : rstate)
  (* ^^ the run ends at the result [c] *)
| OUb (why : PrimString.string)
| OUnsup (why : PrimString.string)
| OLoop
| OFuel.

(** What the runner reports for a call: the value, undefined behavior with
    its reason, a stop that is not undefined behavior, a loop of the machine,
    or the end of the fuel. [RStartup r]: the initialization of the objects
    with static storage duration ends with [r]. *)
Inductive report : Type :=
| RValue (v : val)
| RUb (why : PrimString.string)
| RUnsup (why : PrimString.string)
| RLoop
| RFuel
| RStartup (r : report).

(** The address of a global object without a name ([xptr]). The OCaml code
    of the runner gives it as the address of that object
    ([global_ptr_encode_vaddr]). *)
Definition anon_addr (o : obj_name) : option N :=
  match o with
  | Nglobal (Nanon a) => Some a
  | _ => None
  end.

Section run.
  Context (tu : translation_unit).

  Definition run_genv : genv := Build_genv tu bitsize.W64.
  #[local] Notation σ := run_genv.

  (** ** Runs *)

  Variant running : Type :=
  | Running (c : cfg) (s : rstate)
  | Stopped (o : outcome).

  (** The place of a configuration ([describe]). For a call, the name of the
      function and the form of its body. *)
  Definition describe_call (c : cfg) : PrimString.string :=
    match c with
    | (Fcall _ fp _, _) =>
        let syms := NM.elements tu.(symbols) in
        match xaddr σ fp ,
              List.find (fun no => bool_decide (xaddr σ (_global (resolve:=σ) no.1) = xaddr σ fp)) syms with
        | Some _ , Some (n, o) =>
            let body :=
              match o with
              | Ofunction f =>
                  match f.(f_body) , f.(f_arity) with
                  | None , _ => "no body"
                  | Some (Builtin b) , _ => cat "builtin " b
                  | Some (Impl _) , Ar_Variadic => "variadic"
                  | Some (Impl _) , _ => "a body"
                  end
              | Omethod m =>
                  match m.(m_body) with
                  | None => "method, no body"
                  | Some Defaulted => "method, defaulted"
                  | Some _ => "method"
                  end
              | Oconstructor k =>
                  match k.(c_body) with
                  | None => "constructor, no body"
                  | Some Defaulted => "constructor, defaulted"
                  | Some _ => "constructor"
                  end
              | Odestructor _ => "destructor"
              | Ovar _ _ => "variable"
              end in
            cat (cat (cat "a call of " (default "?" (name_notation.printer.print_name n))) " (") (cat body ")")
        | _ , _ => describe c
        end
    | _ => describe c
    end.

  Definition step1 (r : running) : running :=
    match r with
    | Running c s =>
        match xstep σ c s with
        | XStep c' s' =>
            (* The machine goes to [Funsupported] from the place that it
               does not model: the report names that place. *)
            match c'.1 with
            | Funsupported => Stopped (OUnsup (cat "the machine does not model: " (describe_call c)))
            | Floop => Stopped OLoop
            | _ => Running c' s'
            end
        | XValue => Stopped (ODone c s)
        | XUbStop w => Stopped (OUb w)
        | XUnsupStop w => Stopped (OUnsup w)
        | XLoopStop => Stopped OLoop
        end
    | Stopped _ => r
    end.

  (** [fuel] steps. *)
  Fixpoint steps (fuel : positive) (r : running) {struct fuel} : running :=
    match r with
    | Stopped _ => r
    | Running _ _ =>
        match fuel with
        | xH => step1 r
        | xO fuel => steps fuel (steps fuel r)
        | xI fuel => step1 (steps fuel (steps fuel r))
        end
    end.

  Definition xrun (fuel : positive) (c : cfg) (s : rstate) : outcome :=
    match steps fuel (Running c s) with
    | Stopped o => o
    | Running _ _ => OFuel
    end.

  (** ** The start of the program *)

  (** The functions of the C++ runtime and of the C library that the runner
      gives a body: the allocation and deallocation functions, and the
      functions on the bytes of objects ([BOmem]). The names are those of
      [builtin_decode]. *)
  Definition runtime_builtin (n : obj_name) : option BuiltinFn :=
    match n with
    | Nglobal (Nop _ (OONew arr) args) =>
        match args with
        | [_; Tptr Tvoid] => Some "operator new(placement)"
        | _ => Some (if arr then "operator new[]" else "operator new")
        end
    | Nglobal (Nop _ (OODelete arr) args) =>
        let sized := match args with [_; Tnum _ _] => true | _ => false end in
        Some (match arr , sized with
              | false , false => "operator delete"
              | false , true => "operator delete(sized)"
              | true , false => "operator delete[]"
              | true , true => "operator delete[](sized)"
              end)
    (* The functions of the C library on the bytes of objects. *)
    | Nglobal (Nfunction _ nm _) | Nglobal (Nid nm) =>
        match builtin_decode nm with
        | Some (BOmem _) => Some nm
        | _ => None
        end
    | _ => None
    end.

  (** The code of the program: an entry for each symbol with code. A
      function of [runtime_builtin] without a body in the translation unit
      gets the body of the runtime. *)
  Definition load_code (m : xmem) (no : obj_name * ObjValue) : xmem :=
    match no.2 , xaddr σ (_global (resolve:=σ) no.1) with
    | Ovar _ _ , _ | _ , None => m
    | Ofunction f , Some a =>
        let o :=
          match f.(f_body) , runtime_builtin no.1 with
          | None , Some b =>
              Ofunction (Build_Func f.(f_return) f.(f_params) f.(f_cc) f.(f_arity)
                           f.(f_exception) f.(f_attrs) (Some (Builtin b)))
          | _ , _ => no.2
          end in
        set_code (PM.add (xkey a) o) m
    | o , Some a => set_code (PM.add (xkey a) o) m
    end.

  (** The initializers that the runner takes for constant initializers: the
      objects with such an initializer are initialized before the other
      objects ([basic.start.static]/2). The check is syntactic and
      incomplete: a constant initializer that it does not find runs with
      the dynamic initializers. *)
  Fixpoint const_init (e : Expr) : bool :=
    match e with
    | Eint _ _ | Echar _ _ | Ebool _ | Enull | Estring _ _ | Eimplicit_init _ => true
    | Eaddrof (Eglobal _ _) => true
    | Ecast (Carray2ptr | Cfun2ptr) (Eglobal _ _) => true
    | Ecast (Cintegral _ | Cnoop _ | Cnull2ptr _ | Cint2bool | Cbitcast _ | Cint2float _ |
             Cfloat _ | Cfloat2int _ | Cfloat2bool | Cptr2bool) e => const_init e
    | Eunop _ e _ => const_init e
    | Ebinop _ e1 e2 _ | Eseqand e1 e2 | Eseqor e1 e2 => const_init e1 && const_init e2
    | Eif e1 e2 e3 _ => const_init e1 && const_init e2 && const_init e3
    | Einitlist es None _ => forallb const_init es
    | Eandclean e => const_init e
    | _ => false
    end.

  (** The value of the zero initialization of a scalar object. *)
  Definition zero_val (ty : type) : val := default Vundef (zero_init_val tu ty).

  (** The storage of the object [no] with static storage duration, with the
      zero initialization of the scalar objects and of the arrays of scalar
      objects ([basic.start.static]/2). An array with an initializer becomes
      an array that the machine keeps, and the storage of an object of class
      type becomes storage that the machine keeps, as for a local object. *)
  Definition load_var (m : xres xmem) (no : obj_name * ObjValue) : xres xmem :=
    m ← m;;;
    match no.2 with
    | Ovar _ global_init.Extern => XOk m
    | Ovar ty init =>
        match xaddr σ (_global (resolve:=σ) no.1) with
        | None => XUnsup "a global object without an address"
        | Some a =>
            (* A variable with block scope ([global_init.Delayed]) is as a
               variable with an initializer: its declaration initializes
               it ([Dinit]). *)
            let has_init := match init with
                            | global_init.Init _ | global_init.Delayed => true
                            | _ => false
                            end in
            let blk k :=
              set_zero (PM.add (xkey (blk_of a)) SSnone)
                (set_blocks (PM.add (xkey (blk_of a)) (x_size σ ty, k)) m) in
            match scalar_type ty with
            | Some (sty, _) =>
                XOk (set_cells (PM.add (xkey a) (XCell sty (zero_val sty) false)) (blk XKscalar))
            | None =>
                match array_scalar ty , size_of σ (default Tvoid (array_elem ty)) with
                | Some (ety, _, n) , Some sz =>
                    if has_init then XOk (set_arrays (PM.add (xkey a) (ety, n)) (blk XKarray))
                    else
                      XOk (set_cells
                             (foldN (fun cs i =>
                                       PM.add (xkey (a + i * sz)%N) (XCell ety (zero_val ety) false) cs)
                                n) (blk XKarray))
                | _ , _ =>
                    match decompose_type ty with
                    | (_, Tnamed cls) => XOk (set_objs (pm_set a cls XSkept) (blk XKobj))
                    | (_, Tarray ety n) =>
                        XOk (set_arrays (PM.add (xkey a) (erase_qualifiers ety, n)) (blk XKarray))
                    | (_, (Tref t | Trv_ref t)) =>
                        XOk (set_cells (PM.add (xkey a) (XCell (Tref (erase_qualifiers t)) Vundef false))
                               (blk XKscalar))
                    | _ => XOk (blk XKobj)
                    end
                end
            end
        end
    | _ => XOk m
    end.

  (** The initialization of the object [no] by its initializer
      ([Finitialize]), then the destruction of the temporaries. *)
  Definition init_var (fuel : positive) (const : bool) (s : xres rstate)
      (no : obj_name * ObjValue) : xres rstate :=
    s ← s;;;
    match no.2 with
    | Ovar ty (global_init.Init e) =>
        if negb (bool_decide (const_init e = const)) then XOk s else
        let p := _global (resolve:=σ) no.1 in
        let ρ := Remp None None Tvoid in
        (* A reference: [Finitref], as for a local reference ([plan_decl_ref]). *)
        let f := match ref_type ty with
                 | Some (t, rv) => Finitref tu ρ t rv p e
                 | None => Finitialize tu ρ ty p e
                 end in
        match xrun fuel (f, [KFinit_clean tu]) s with
        | ODone _ s' => XOk s'
        | OUb w => XUb w
        | OUnsup w => XUnsup w
        | OLoop => XUnsup "a loop of the machine"
        | OFuel => XUnsup "out of fuel"
        end
    | _ => XOk s
    end.

  (** The state of the program before the first call. *)
  Definition startup (fuel : positive) : xres rstate :=
    let syms := NM.elements tu.(symbols) in
    m ← foldl load_var (XOk (foldl load_code xmem_empty syms)) syms;;;
    foldl (init_var fuel false) (foldl (init_var fuel true) (XOk (RState m nil)) syms) syms.

  (** ** Calls *)

  (** The function without parameters with the name [id] in the global
      namespace. *)
  Definition find_entry (id : ident) : option (obj_name * Func) :=
    let is_entry (no : obj_name * ObjValue) :=
      match no.1 , no.2 with
      | Nglobal (Nfunction _ id' nil) , Ofunction f =>
          if bool_decide (id' = id) then Some (no.1, f) else None
      | _ , _ => None
      end in
    head (omap is_entry (NM.elements tu.(symbols))).

  (** The call of the function, the destruction of its result object
      ([KFcall_ret], as for a call expression), and the value. *)
  Definition call_entry (fuel : positive) (s : rstate) (nf : obj_name * Func) : report :=
    let '(n, f) := nf in
    let c := (Fcall (type_of_value (Ofunction f)) (_global (resolve:=σ) n) nil,
              [KFcall_ret tu VCo f.(f_return) 1%free 1%free]) in
    match xrun fuel c s with
    | ODone (Fret (Rval v _), nil) _ => RValue v
    | ODone c _ => RUnsup (cat "runner: a result that is not a value: " (describe c))
    | OUb w => RUb w
    | OUnsup w => RUnsup w
    | OLoop => RLoop
    | OFuel => RFuel
    end.

  Definition run_unit (fuel : positive) (ids : list ident) : list (ident * report) :=
    let st := startup fuel in
    (fun id =>
       (id, match find_entry id , st with
            | None , _ => RUnsup "runner: no function without parameters of this name"
            | Some nf , XOk s => call_entry fuel s nf
            | Some _ , XUb w => RStartup (RUb w)
            | Some _ , XUnsup w => RStartup (RUnsup w)
            end)) <$> ids.
End run.
