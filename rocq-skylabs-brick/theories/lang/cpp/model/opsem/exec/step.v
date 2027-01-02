(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * An executable step function for the complete machine

Claude (an AI model of Anthropic) wrote this file.

[xstep σ c s] computes one successor of the configuration [c] of the complete
machine ([complete_machine]) with the memory [xmem] ([mem.v]). It is a
function for the relation [mstep]: it runs [plan σ c] and interprets the
action.
There is one exception: for the result of a unary or a binary operator,
[xstep] does two steps of the machine. It does not push the frame [KFany_nan],
because the runner takes the computed NaN for this frame.

- For the actions that are data ([Atau], [Aload], [Astore], ...), the step is
  the interpretation of the action with the functions of the memory.
- The actions [Apure] and [Amem] hold a predicate, which a function cannot
  run. For them, [xpure] computes the successor again from the configuration.
  It has one case for each place of [plan] that gives such an action. This
  is a second definition of these steps: a difference from [plan] is an error
  of this file.
- For the nondeterministic actions, the step takes one successor: the left
  alternative of [Achoice], and the first pending item of the arguments of a
  call. Thus a run evaluates in one of the orders that C++ permits.
- For [Aassume φ c] and [Acheck φ c], the step goes to [c]: it assumes the
  property [φ], which holds for each well-typed AST.

The step also keeps the bodies of the <<switch>> statements that wait for
their operand ([rs_sw]): the frame [KFswitch_sel] has the entries of the body
as predicates, and the step needs the labels.

A step that the function does not compute gives [XUnsupStop]. That is a limit
of the runner or of the machine, not undefined behavior. The step gives
[XUbStop] only with a reason that names the undefined behavior.

No lemma connects [xstep] to [mstep] yet. *)

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.model.opsem.machine.
Require Import skylabs.lang.cpp.model.opsem.exec.prim.
Require Import skylabs.lang.cpp.model.opsem.exec.mem.
Require Import skylabs.lang.cpp.model.opsem.exec.tags.

#[local] Open Scope pstring_scope.
#[local] Open Scope xres_scope.
#[local] Existing Instance xmem_mem.

(** The state of a run: the memory, and the bodies of the <<switch>>
    statements whose operands the machine evaluates (the innermost first). *)
Record rstate : Type := RState
{ rs_mem : xmem
; rs_sw : list (list Stmt) }.

Definition rs_set_mem (s : rstate) (m : xmem) : rstate := RState m s.(rs_sw).

(** The result of one step. *)
Variant xout : Type :=
| XStep (c : cfg) (s : rstate)
| XValue
  (* ^^ the configuration is a result *)
| XUbStop (why : PrimString.string)
  (* ^^ no step: undefined behavior, with the reason *)
| XUnsupStop (why : PrimString.string)
  (* ^^ no step that the runner computes *)
| XLoopStop.
  (* ^^ the machine loops *)

Definition cat (a b : PrimString.string) : PrimString.string := PrimString.cat a b.

(** The place of a configuration: the constructors of its focus, of the
    expression or statement of the focus, and of the first frame. *)
Definition describe (c : cfg) : PrimString.string :=
  let ty t :=
    match drop_qualifiers t with
    | Tarray et _ => cat " Tarray of " (type_tag (drop_qualifiers et))
    | t' => cat " " (type_tag t')
    end in
  let expr e :=
    match e with
    | Ecast k _ => cat " Ecast " (cast_tag k)
    | Eunsupported msg _ => cat " Eunsupported: " msg
    | _ => cat " " (expr_tag e)
    end in
  let fr := match c.2 with
            | k :: _ => cat " / " (frame_tag k)
            | nil => ""
            end in
  cat (cat (focus_tag c.1)
         (match c.1 with
          | Feval _ _ _ e | Fdiscard _ _ e | Fbf _ _ e | Ficall _ _ _ e | Finitref _ _ _ _ _ e => expr e
          | Finitialize _ _ t _ e | Finit _ _ t _ e => cat (expr e) (cat " at" (ty t))
          | Fexec _ _ s => cat " " (stmt_tag s)
          | Fdecl _ _ d =>
              cat (cat " " (vardecl_tag d))
                (match d with
                 | Dvar _ t init => cat (ty t) (if init is Some e then cat " =" (expr e) else " without initializer")
                 | Dinit _ _ t _ => ty t
                 | _ => ""
                 end)
          | _ => ""
          end)) fr.

(** ** The entries of a <<switch>> as functions *)

Definition x_branch (sb : SwitchBranch) (z : Z) : bool :=
  match sb with
  | Exact i => Z.eqb z i
  | Range lo hi => Z.leb lo z && Z.leb z hi
  end.

Definition x_default (ls : list SwitchBranch) (z : Z) : bool :=
  forallb (fun sb => negb (x_branch sb z)) ls.

(** [wp_switch_block] with decidable entries. *)
Fixpoint x_switch_block (Ldef : option (Z -> bool)) (ls : list Stmt)
    : option (list ((Z -> bool) * list Stmt)) :=
  match ls with
  | Scase sb :: ls => (fun x => (x_branch sb, ls) :: x) <$> x_switch_block Ldef ls
  | Sdefault :: ls =>
      match Ldef with
      | None => None
      | Some def => (fun x => (def, ls) :: x) <$> x_switch_block None ls
      end
  | s :: ls' =>
      if (if is_decl s then no_case (Sseq ls') else no_case s) then x_switch_block Ldef ls'
      else None
  | nil =>
      match Ldef with
      | None => Some nil
      | Some def => Some ((def, nil) :: nil)
      end
  end.

Section step.
  Context (σ : genv) `{RB : RawBytes}.

  #[local] Notation plan_c := (plan (CF:=complete_machine) σ).
  #[local] Notation enter_code_c := (enter_code (CF:=complete_machine) σ).
  #[local] Notation Fgap_c := (Fgap (CF:=complete_machine)).

  (** The result of <<sizeof>> and <<alignof>>: a value of type
      <<size_t>>. *)
  Definition x_size_t (tu : translation_unit) (why : PrimString.string) (o : option N) : xres N :=
    n ← xsome why o;;;
    if x_has_type σ tu (Vn n) (abi.size_t_type (genv_abi σ)) then XOk n
    else XUnsup "a size that is not a value of size_t".

  (** The step that the result [x] gives. *)
  Definition xk {A} (x : xres A) (k : A -> cfg * rstate) : xout :=
    match x with
    | XOk a => let '(c, s) := k a in XStep c s
    | XUb w => XUbStop w
    | XUnsup w => XUnsupStop w
    end.

  Definition x_int (w : val) : xres Z :=
    match w with
    | Vint z => XOk z
    | _ => XUnsup "a value that is not an integer (a raw byte or an indeterminate value)"
    end.

  (** ** Atomic operations ([atom_step]) *)

  Definition x_atom (m : xmem) (ty : type) (op : atom_op) : xres (xmem * val) :=
    match op with
    | AOload p => v ← x_load σ m ty p;;; XOk (m, v)
    | AOstore p v => m' ← x_store σ m ty false p v;;; XOk (m', Vundef)
    | AOxchg p v =>
        w ← x_load σ m ty p;;; m' ← x_store σ m ty false p v;;; XOk (m', w)
    | AOfetch post sz sgn f p n =>
        w ← x_load σ m ty p;;;
        n0 ← x_int w;;;
        let r := atom_eval (genv_abi σ) sz sgn f n0 n in
        m' ← x_store σ m ty false p (Vint r);;;
        XOk (m', Vint (if post then r else n0))
    end.

  (** ** The steps of [Apure] and [Amem] *)

  (** [whole_obj]. *)
  Definition x_whole (m : xmem) (p : ptr) (path : list globname) : xres (globname * ptr) :=
    match path with
    | md :: vb :: rest =>
        if bool_decide (vb ∈ class_vbases (genv_tu σ) md) then
          pd ← x_vphase σ m md vb (p ,, base_to_derived vb rest);;; XOk (md, pd)
        else XOk (md, p ,, base_to_derived md (vb :: rest))
    | [md] => XOk (md, p)
    | nil => XUnsup "runner: an empty identity path"
    end.

  (** The steps of [plan_ret]: the result [r] for the frame [fr]. *)
  Definition xpure_ret (r : res) (fr : frame) (K : list frame) (s : rstate) : xout :=
    let m := s.(rs_mem) in
    let go {A} (x : xres A) (k : A -> cfg) := xk x (fun a => (k a, s)) in
    match fr , r with
    | KFbf_field (Some t) d , Rval (Vptr p) free =>
        go (x_ref σ m t p) (fun _ => (Fret (Rbf p (Some d) free), K))
    | KFbf_cond ty tu ρ th el , Rval w free =>
        go (x_truth σ ty w) (fun b => (Fbf tu ρ (if b then th else el), KFaddfree free :: K))
    | KFunop tu o t1 t , Rval w free =>
        go (x_unop σ tu o t1 t w) (fun v' => (Fret (Rval v' free), K))
    | KFseqand ty1 ty2 tu ρ e2 , Rval w free1 =>
        go (x_truth σ ty1 w) (fun b =>
          if b then (Feval VCo tu ρ e2, KFtobool ty2 free1 :: K)
          else (Fret (Rval (Vbool false) free1), K))
    | KFseqor ty1 ty2 tu ρ e2 , Rval w free1 =>
        go (x_truth σ ty1 w) (fun b =>
          if b then (Fret (Rval (Vbool true) free1), K)
          else (Feval VCo tu ρ e2, KFtobool ty2 free1 :: K))
    | KFtobool ty free1 , Rval w free2 =>
        go (x_truth σ ty w) (fun b => (Fret (Rval (Vbool b) (free2 >*> free1)%free), K))
    | KFderef ty , Rval (Vptr p) free =>
        go (x_ref σ m ty p) (fun _ => (Fret (Rloc p free), K))
    | KFcond vc ty tu ρ th el , Rval w free =>
        go (x_truth σ ty w) (fun b => (Feval vc tu ρ (if b then th else el), KFaddfree free :: K))
    | KFcond2_br vc tty tu ρ th el free1 , Rval w free2 =>
        go (x_truth σ tty w) (fun b =>
          (Feval vc tu ρ (if b then th else el), KFaddfree (free2 >*> free1)%free :: K))
    | KFinit_cond2_br tty tu ρ ty p th el free1 , Rval w free2 =>
        go (x_truth σ tty w) (fun b =>
          (Finit tu ρ ty p (if b then th else el), KFinit_addfree (free2 >*> free1)%free :: K))
    | KFinit_cond tty tu ρ ty p th el , Rval w free =>
        go (x_truth σ tty w) (fun b =>
          (Finit tu ρ ty p (if b then th else el), KFinit_addfree free :: K))
    | KFint2bool ty , Rval w free =>
        go (x_int2bool σ ty w) (fun b => (Fret (Rval (Vbool b) free), K))
    | KFintegral tu from to , Rval w free =>
        go (x_integral σ tu from to w) (fun v' => (Fret (Rval v' free), K))
    | KFfloat tu from to , Rval w free =>
        go (x_float σ tu from to w) (fun v' => (Fret (Rval v' free), K))
    (* The value that was computed or read is one of the permitted results
       ([m_any_nan]): the runner takes this NaN. *)
    | KFany_nan _ , Rval w free => go (XOk w) (fun v' => (Fret (Rval v' free), K))
    | KFoffset_loc ty off , Rloc p free =>
        go (x_ref σ m ty (p ,, off)) (fun _ => (Fret (Rloc (p ,, off) free), K))
    | KFdyncast src ot , Rval (Vptr p) free =>
        go (x_derivation σ m p src) (fun mdc =>
          match dyncast_res σ mdc ot with
          | Some (Some off) => (Fret (Rval (Vptr (p ,, off)) free), K)
          | Some None => (Fret (Rval (Vptr nullptr) free), K)
          | None => (Fgap_c, K)
          end)
    | KFdyncast_loc src target , Rloc p free =>
        go (x_derivation σ m p src) (fun mdc =>
          match dyncast_res σ mdc (Some target) with
          | Some (Some off) => (Fret (Rloc (p ,, off) free), K)
          | _ => (Fgap_c, K)
          end)
    | KFtypeid cls t , Rloc p free =>
        go (x_derivation σ m p cls) (fun mdc =>
          match mdc with
          | most_derived :: _ =>
              if typeid_ok (Tnamed most_derived)
              then (Ftypeinfo (Tnamed most_derived) t free, K)
              else (Fgap_c, K)
          | nil => (Fgap_c, K)
          end)
    | KFinit_ref ty p , Rloc p' free =>
        go (x_ref σ m ty p') (fun _ =>
          (Fret (Rval (Vptr p') free), KFinit_store (Tref ty) false p :: K))
    | KFarith tu o from tl tr resT to w2 , Rval w1 _ =>
        go (x_arith σ m tu o from tl tr resT to w1 w2) (fun w' => (Fret (Rval w' 1%free), K))
    | KFbinop1 tu o t1 t2 t w2 , Rval w1 _ =>
        go (x_binop σ m tu o t1 t2 t w1 w2) (fun w' => (Fret (Rval w' 1%free), K))
    | KFmember nm mm ty , Rloc p free | KFmember nm mm ty , Rval (Vptr p) free =>
        let pf := p ,, o_field σ (Field nm mm) in
        go (x_ref σ m (erase_qualifiers ty) pf) (fun _ => (Fret (Rloc pf free), K))
    | KFignore (Some t) vc tu ρ e , Rval (Vptr p) free1 =>
        go (x_ref σ m t p) (fun _ => (Feval vc tu ρ e, KFaddfree free1 :: K))
    | KFif ty tu ρ thn els , Rval w free =>
        go (x_truth σ ty w) (fun b =>
          (Ffree tu free, KFthen (Fexec tu ρ (if b then thn else els)) :: K))
    | KFswitch_sel ty tu ρ _ w , Rdone =>
        match s.(rs_sw) with
        | b :: sw =>
            match w , x_switch_block (Some (x_default (get_cases b))) b with
            | Vint z , Some cases =>
                match List.find (fun x => x.1 z) cases with
                | Some x => XStep (Fblock tu ρ x.2, K) (RState m sw)
                | None => XUnsupStop "a switch without an entry for the value"
                end
            | _ , _ => XUnsupStop "a switch on a value that is not an integer"
            end
        | nil => XUnsupStop "runner: no body for this switch"
        end
    | KFdelete tu global fn ty , Rval (Vptr p) free =>
        let destroy (md : globname) (q : ptr) : cfg :=
          let t := tqualified (take_qualifiers ty) (Tnamed md) in
          delete_cfg σ tu global fn t q (Rval Vundef free) K in
        match drop_qualifiers ty with
        | Tnamed cls =>
            match tu.(types) !! cls ≫= nv_struct_of with
            | Some st =>
                go (path ← x_derivation σ m p cls;;;
                    match get_impl (σ:=σ) cls path st.(s_dtor) ,
                          (genv_tu σ).(types) !! cls with
                    | Some (_, impl, off) , Some (Gstruct _) => XOk (impl, p ,, off)
                    | _ , _ => x_whole m p path
                    end)
                   (fun x => destroy x.1 x.2)
            | None => XUnsupStop "runner: a delete-expression for a class without a definition"
            end
        | _ => XUnsupStop "runner: a delete-expression for a type that is not a class"
        end
    | KFptr2int sz sgn , Rval (Vptr p) free =>
        match xaddr σ p with
        | Some va =>
            XStep (Fret (Rval (Vint (match sgn with
                                     | Signed => to_signed (int_rank.bitsize (genv_abi σ) sz)
                                     | Unsigned => trim (int_rank.bitsN (genv_abi σ) sz)
                                     end (Z.of_N va))) free), K) s
        | None => XUnsupStop "the address of a pointer without an address"
        end
    | KFdelete_arr tu global fn ety , Rval (Vptr p) free =>
        go (x_new_array σ m ety p) (fun n =>
          delete_arr_cfg σ tu global fn ety n p (Rval Vundef free) K)
    | KFvbcast derived vb ty true , Rval (Vptr p) free =>
        go (x_vbase σ m derived vb p) (fun pvb => (Fret (Rval (Vptr pvb) free), K))
    | KFvbcast derived vb ty false , Rloc p free =>
        go (pvb ← x_vbase σ m derived vb p;;; _ ← x_ref σ m ty pvb;;; XOk pvb)
           (fun pvb => (Fret (Rloc pvb free), K))
    | KFthis ty , Rloc p free | KFthis ty , Rval (Vptr p) free =>
        go (x_ref σ m ty p) (fun _ => (Fret (Rloc p free), K))
    | _ , _ => XUnsupStop (cat "runner: no function for this step: Fret / " (frame_tag fr))
    end.

  Definition xpure (c : cfg) (s : rstate) : xout :=
    let m := s.(rs_mem) in
    let '(f, K) := c in
    let go {A} (x : xres A) (k : A -> cfg) := xk x (fun a => (k a, s)) in
    match f with
    (* [plan_args] in the order [nd]: the first pending item. *)
    | Fargs evaluation_order.nd tu ρ (it :: post) acc fin =>
        XStep (Farg tu ρ it, KFargs evaluation_order.nd tu ρ post acc 0 fin :: K) s
    | Fatom_args tu ρ ao ty (e :: post) acc =>
        XStep (Feval VCo tu ρ e, KFatom_arg tu ρ ao ty post acc 0 :: K) s
    | Fforward ak pp psz f =>
        go (vp ← x_load σ m (Tptr Tvoid) pp;;;
            vn ← x_load σ m (abi.size_t_type (genv_tu σ).(abi)) psz;;;
            match vp , vn with
            | Vptr p , Vint n =>
                if bool_decide (p = nullptr) then XOk tt
                else _ ← x_free_storage σ m ak (Some (Z.to_N n)) p;;; XOk tt
            | _ , _ => XUnsup "the arguments of a sized deallocation function"
            end) (fun _ => (f, K))
    | Feval VCo tu ρ (Esizeof ety _) =>
        go (x_size_t tu "sizeof of a type without a size"
              (size_of σ (drop_reference (match ety with inl t => t | inr e => type_of e end))))
           (fun n => (Fret (Rval (Vn n) 1%free), K))
    | Feval VCo tu ρ (Ealignof ety _) =>
        go (x_size_t tu "alignof of a type without an alignment"
              (align_of (σ:=σ) (drop_reference (match ety with inl t => t | inr e => type_of e end))))
           (fun n => (Fret (Rval (Vn n) 1%free), K))
    | Fapply2 (Obinop tu o t1 t2 t) (Rval w1 _) (Rval w2 _) free =>
        go (x_binop σ m tu o t1 t2 t w1 w2) (fun v' => (Fret (Rval v' free), K))
    | Fapply2 (Osubscript side ity t) r1 r2 free =>
        let '(rb, ri) := if side then (r1, r2) else (r2, r1) in
        match res_ptr rb , ri with
        | Some p , Rval w _ =>
            go (z ← x_int w;;;
                _ ← x_ref σ m t (p .[ erase_qualifiers t ! z ]);;; XOk z)
               (fun z => (Fret (Rloc (p .[ erase_qualifiers t ! z ]) free), K))
        | _ , _ => XUnsupStop "runner: a subscript without a pointer and an index"
        end
    | Fcall ft fp args =>
        match x_code σ m fp with
        | Some o =>
            if bool_decide (ft = type_of_value o) then XStep (enter_code_c o args (noexcept_frames (CF:=complete_machine) o K)) s
            else XUnsupStop "a call through a function type that is not the type of the function"
        | None => XUnsupStop "a call of a pointer that has no code"
        end
    | Fvcall tq cls fn fty this args =>
        match x_derivation σ m this cls with
        | XOk path =>
            match get_impl (σ:=σ) cls path fn with
            | Some (fa, impl, off) =>
                XStep (Fcall (Tmember_func (tqualified tq (Tnamed impl)) fty) fa
                         (_offset_ptr this off :: args), K) s
            | None =>
                match dispatch.vdispatch σ cls path fn with
                | Some r => XStep (Fvimpl tq fty this args r, K) s
                | None => XUbStop "a virtual call without a final overrider with a body ([class.abstract]/6)"
                end
            end
        | XUb w => XUbStop w
        | XUnsup w => XUnsupStop w
        end
    | Fbuiltin op rty nil vs =>
        go (x_builtin σ op (rev vs)) (fun v => (Fbuiltin_res rty v, K))
    (* The runner adds the object to the memory at its first use. *)
    | Ftypeinfo ty t free =>
        xk (x_type_info σ m ty t) (fun pm => ((Fret (Rloc pm.1 free), K), rs_set_mem s pm.2))
    (* [plan_vb_dtors]. *)
    | Fvb_dtors tu cls p (vb :: vbs) =>
        match nv_dtor tu vb with
        | Some dn =>
            go (x_vbase σ m cls vb p) (fun pvb =>
              (Fident IOsettle vb pvb (Fcall (dtor_type vb) (_global dn) [pvb]),
               KFvdtor_ret tu cls p vbs :: K))
        | None => XUnsupStop "runner: a virtual base without a destructor"
        end
    (* [plan_vimpl]. *)
    | Fvimpl tq fty this args (dispatch.VAbove phase vb rest top tpath c fn) =>
        let call (q : ptr) :=
          (Fcall (Tmember_func (tqualified tq (Tnamed c)) fty) (_global fn) (q :: args), K) in
        go (pd ← x_vphase σ m phase vb (this ,, base_to_derived vb rest);;;
            match top with
            | None => XOk (pd ,, derived_to_base phase tpath)
            | Some mb => pm ← x_vbase σ m phase mb pd;;; XOk (pm ,, derived_to_base mb tpath)
            end) call
    (* [plan_decl] for [Dinit]. *)
    | Fdecl tu ρ (Dinit _ nm ty init) =>
        match x_static σ m nm with
        | XOk st =>
            match static_next (CF:=complete_machine) σ tu ρ nm ty init st K with
            | Some c' => XStep c' s
            | None =>
                XUbStop "the control enters the declaration of a variable with static storage duration again during its initialization ([stmt.dcl]/3)"
            end
        | XUb w => XUbStop w
        | XUnsup w => XUnsupStop w
        end
    (* [plan_const] for a union. *)
    | Fconst from to p ty =>
        match (decompose_type ty).2 with
        | Tnamed cls =>
            match (genv_tu σ).(types) !! cls with
            | Some (Gunion u) =>
                go (x_union_active σ m cls p) (fun oi =>
                  (match oi with
                   | Some i =>
                       match u.(u_fields) !! i with
                       | Some mb =>
                           if mb.(mem_mutable) then Fret Rdone
                           else Fconst from to (p ,, o_field σ (Field cls mb.(mem_name)))
                                  mb.(mem_type)
                       | None => Fgap_c
                       end
                   | None => Fret Rdone
                   end, K))
            | _ => XUnsupStop "runner: a change of constness for a class that is not a union"
            end
        | _ => XUnsupStop "runner: a change of constness for a type that is not a class"
        end
    | Fret r =>
        match K with
        | fr :: K => xpure_ret r fr K s
        | nil => XUnsupStop "runner: a result without a frame"
        end
    | _ => XUnsupStop (cat "runner: no function for this step: " (describe c))
    end.

  (** ** The step *)

  (** The reason of a configuration without a step ([Astuck]), if the
      configuration shows one. *)
  Definition stuck_reason (c : cfg) : xout :=
    match c with
    | (Fret Rdone, KFcallee _ (Goto _) :: _) =>
        XUnsupStop "a goto to a label that is in a nested statement or after a declaration"
    | (Fterminate, _) => XUnsupStop "a call of std::terminate ([except.terminate])"
    | (Fstuck, _) =>
        XUbStop "the use of an indeterminate value ([basic.indet]/2)"
    | (Fapply2 (Omptr_field _ _ | Omptr_fun _) _ _ _, _) =>
        XUbStop "the use of a null pointer to member ([expr.mptr.oper]/6)"
    | (Fret Rdone, KFcallee ret (Normal | ReturnVoid) :: _) =>
        XUbStop "the end of a function that returns a value, without a return statement ([stmt.return]/4)"
    | _ => XUnsupStop (cat "no step (no reason for undefined behavior): " (describe c))
    end.

  Definition xstep (c : cfg) (s : rstate) : xout :=
    let m := s.(rs_mem) in
    let mem (x : xres xmem) (c1 : cfg) := xk x (fun m' => (c1, rs_set_mem s m')) in
    let new (x : xres (ptr * xmem)) (k : ptr -> cfg) :=
      xk x (fun pm => (k pm.1, rs_set_mem s pm.2)) in
    match plan_c c with
    | Atau c' =>
        XStep c' (match c with
                  | (Fexec _ _ (Sswitch None None _ (Sseq b)), _) => RState m (b :: s.(rs_sw))
                  (* An exception leaves the condition of a <<switch>>. *)
                  | (Funwind _ _ _ _ FreeTemps.id, (KFswitch _ _ _ _ | KFswitch_sel _ _ _ _ _) :: _) =>
                      if c'.1 is Funwind _ _ _ _ _ then RState m (tl s.(rs_sw)) else s
                  | _ => s
                  end)
    | Achoice c1 _ => XStep c1 s
    | Apure _ | Amem _ => xpure c s
    | Aload ty p k => xk (x_load σ m ty p) (fun v => (k v, s))
    | Astore ty b p v c1 => mem (x_store σ m ty b p v) c1
    | Aalloc ty k => new (x_alloc σ m ty) k
    | Afree ty p c1 => mem (x_free σ m ty p) c1
    | Aretag ty b b' p c1 => mem (x_retag σ m ty b b' p) c1
    | Aalloc_array ty n k => new (x_alloc_array σ m ty n) k
    | Aclaim_array ty n p c1 => mem (x_claim_array σ m ty n p) c1
    | Aalloc_obj ty k => new (x_alloc_obj σ m ty) k
    | Aclaim_obj ty p c1 => mem (x_claim_obj σ m ty p) c1
    | Acheck_obj ty p c1 => xk (x_check_obj σ m ty p) (fun _ => (c1, s))
    | Afree_obj ty p c1 => mem (x_free_obj σ m ty p) c1
    | Aabandon p c1 => mem (x_abandon σ m p) c1
    | Akeep_obj ty p c1 => mem (x_keep_obj σ m ty p) c1
    | Aopen_struct cls p c1 => mem (x_open_struct σ m cls p) c1
    | Aclose_struct cls p c1 => mem (x_close_struct σ m cls p) c1
    | Aident op cls p c1 => mem (x_identity σ m op cls p) c1
    | Aatom ty op k => xk (x_atom m ty op) (fun mw => (k mw.2, rs_set_mem s mw.1))
    | Abf_store _ _ _ _ _ _ => XUnsupStop "a store to a bit-field"
    | Anew ty ps k => new (x_new_obj σ m ty ps) k
    | Aalloc_storage ak n k => new (x_alloc_storage σ m ak n) k
    | Afree_storage ak osz p c1 => mem (x_free_storage σ m ak osz p) c1
    | Aend_new md ty p k => new (x_end_new σ m md ty p) k
    | Aopen_union cls oi p c1 => mem (x_open_union σ m cls oi p) c1
    | Aclose_union cls p c1 => mem (x_close_union σ m cls p) c1
    | Acopy_union cls src dst c1 => mem (x_copy_union σ m cls src dst) c1
    | Astatic_set nm st c1 => mem (x_static_set σ m nm st) c1
    | Amem_fn f vs k => xk (x_mem_fn σ m f vs) (fun vm => (k vm.1, rs_set_mem s vm.2))
    | Avbases cls p k => xk (x_vbases σ m cls p) (fun r => (k r.1, rs_set_mem s r.2))
    | Avb_ident enter cls p c1 => mem (x_vb_identity σ m enter cls p) c1
    | Ava op k => xk (x_va σ m op) (fun vm => (k vm.1, rs_set_mem s vm.2))
    | Aassume _ c1 => XStep c1 s
    | Acheck _ c1 => XStep c1 s
    | Aloop => XLoopStop
    | Aunsupported => XUnsupStop (cat "the machine does not model: " (describe c))
    | Astuck => stuck_reason c
    | Avalue => XValue
    end.
End step.
