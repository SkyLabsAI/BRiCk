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
action. If there are several successors, the choices in [s] ([xchoices]) select
one of them.
There is one exception: for the result of a unary or a binary operator that
is not a NaN, [xstep] does two steps of the machine. It does not push the frame
[KFany_nan], which has no effect then.

- For the actions that are data ([Atau], [Aload], [Astore], ...), the step is
  the interpretation of the action with the functions of the memory.
- The actions [Apure] and [Amem] hold a predicate, which a function cannot
  run. For them, [xpure] computes the successor again from the configuration.
  It has one case for each place of [plan] that gives such an action. This
  is a second definition of these steps: a difference from [plan] is an error
  of this file.
- For the nondeterministic actions, [x_choose] selects the successor: one
  alternative of [Achoice], or one pending item of the arguments of a call.
  Thus a run evaluates in one of the orders that C++ permits, and
  different choices give the other orders. There is no choice if the order
  cannot change the result ([x_order_free], [x_pick]).
- [x_sample] selects one of infinitely many successors: the address of a new
  object (above or below the others), and the bits of a NaN (the computed
  NaN, or the same with the other sign). The result of <<memcmp>> is also one
  of many. If such a choice can change the result, the state records it
  ([ch_open]), also if the program does not use the value: then the results of all
  choices of [x_choose] are not all results of the machine.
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

(** ** The choices of a run *)

(** A run takes the choices of [ch_path] first. Then it takes the choices of
    the pseudorandom generator with the state [ch_rng], or the first
    alternative if there is no generator. *)
Record xchoices : Type := XChoices
{ ch_path : list N
; ch_rng : option N
; ch_log : list (N * N)
  (* ^^ the choices of a run without generator, the last one first: the
     alternative and the number of alternatives *)
; ch_open : bool
  (* ^^ the result can depend on a choice of [x_sample] *) }.

(** The generator <<splitmix64>> (Steele, Lea and Flood, 2014). [rng_next] is
    the next state, and [rng_pick g n] is a number below [n] for the state
    [g]. *)
Definition rng_next (g : N) : N := N.land (g + 0x9E3779B97F4A7C15) 0xFFFFFFFFFFFFFFFF.
Definition rng_pick (g n : N) : N :=
  let mix (z k c : N) := N.land (N.lxor z (N.shiftr z k) * c) 0xFFFFFFFFFFFFFFFF in
  let z := mix (mix g 30%N 0xBF58476D1CE4E5B9%N) 27%N 0x94D049BB133111EB%N in
  (N.lxor z (N.shiftr z 31) mod n)%N.

(** The choices for a seed, and for a path without a generator. *)
Definition ch_seed (seed : N) : xchoices :=
  XChoices nil (Some (N.land seed 0xFFFFFFFFFFFFFFFF)) nil false.
Definition ch_along (path : list N) : xchoices := XChoices path None nil false.

(** One of [n] alternatives. *)
Definition ch_choose (n : N) (ch : xchoices) : N * xchoices :=
  if (n <=? 1)%N then (0%N, ch) else
  match ch.(ch_path) , ch.(ch_rng) with
  | i :: path , g =>
      let i := (i mod n)%N in
      (i, XChoices path g ((i, n) :: ch.(ch_log)) ch.(ch_open))
  | nil , Some g =>
      let g := rng_next g in (rng_pick g n, XChoices nil (Some g) ch.(ch_log) ch.(ch_open))
  | nil , None => (0%N, XChoices nil None ((0%N, n) :: ch.(ch_log)) ch.(ch_open))
  end.

(** One of two samples of infinitely many alternatives. *)
Definition ch_sample (ch : xchoices) : bool * xchoices :=
  match ch.(ch_rng) with
  | Some g =>
      let g := rng_next g in
      (bool_decide (rng_pick g 2 = 1%N), XChoices ch.(ch_path) (Some g) ch.(ch_log) ch.(ch_open))
  | None => (false, ch)
  end.

Definition ch_set_open (ch : xchoices) : xchoices :=
  XChoices ch.(ch_path) ch.(ch_rng) ch.(ch_log) true.

(** The state of a run: the memory, the bodies of the <<switch>> statements
    whose operands the machine evaluates (the innermost first), and the
    choices. *)
Record rstate : Type := RState
{ rs_mem : xmem
; rs_sw : list (list Stmt)
; rs_ch : xchoices }.

Definition rs_set_mem (s : rstate) (m : xmem) : rstate := RState m s.(rs_sw) s.(rs_ch).
Definition rs_set_ch (s : rstate) (ch : xchoices) : rstate := RState s.(rs_mem) s.(rs_sw) ch.

Definition x_choose (n : N) (s : rstate) : N * rstate :=
  let '(i, ch) := ch_choose n s.(rs_ch) in (i, rs_set_ch s ch).
Definition x_sample (s : rstate) : bool * rstate :=
  let '(b, ch) := ch_sample s.(rs_ch) in (b, rs_set_ch s ch).
Definition x_set_open (s : rstate) : rstate := rs_set_ch s (ch_set_open s.(rs_ch)).
(** The address of the next new object. *)
Definition x_place (s : rstate) : rstate :=
  let '(b, s) := x_sample s in rs_set_mem s (set_down b s.(rs_mem)).

(** *** Orders that cannot change the result

    Without this reduction, the number of orders of an expression such as
    [a + b + c] would be too large to try all of them. *)

(** The effect of an evaluation, from above.
    - [XEconst]: none. It always ends, with a value that does not depend on the
      memory.
    - [XEread]: it reads the memory. It can have undefined behavior, but it
      always ends, and does not throw.
    - [XEany]: each effect. *)
Variant xeffect : Type := XEconst | XEread | XEany.

Definition xe_max (a b : xeffect) : xeffect :=
  match a , b with
  | XEany , _ | _ , XEany => XEany
  | XEread , _ | _ , XEread => XEread
  | XEconst , XEconst => XEconst
  end.

Fixpoint x_effect (e : Expr) : xeffect :=
  match e with
  | Eint _ _ | Echar _ _ | Ebool _ | Enull | Efloat _ _ | Eenum_const _ _
  | Esizeof (inl _) _ | Ealignof (inl _) _ | Eglobal_member _ _ => XEconst
  | Evar _ _ | Eglobal _ _ | Ethis _ | Eopaque_ref _ _ => XEread
  | Eunop _ e _ | Ederef e _ | Eaddrof e | Emember _ e _ _ _ | Eimplicit e
  | Ecast (Cl2r | Cnoop _ | Cintegral _ | Cint2bool | Cptr2bool | Cfloat2bool | Cbitcast _ |
           Cint2float _ | Cfloat2int _ | Carray2ptr | Cfun2ptr) e => xe_max XEread (x_effect e)
  | Ebinop _ e1 e2 _ | Eseqand e1 e2 | Eseqor e1 e2 | Esubscript e1 e2 _ =>
      xe_max XEread (xe_max (x_effect e1) (x_effect e2))
  | Eif e1 e2 e3 _ => xe_max XEread (xe_max (x_effect e1) (xe_max (x_effect e2) (x_effect e3)))
  | _ => XEany
  end.

(** The order of two evaluations with these effects cannot change the
    result of a program without undefined behavior, or hide undefined
    behavior. *)
Definition xe_free (a b : xeffect) : bool :=
  match a , b with
  | XEconst , _ | _ , XEconst => true
  | XEread , XEread => true
  | _ , _ => false
  end.

(** The end of these temporaries is only the end of the storage of scalar
    objects. *)
Fixpoint x_free_scalars (f : FreeTemps.t) : bool :=
  match f with
  | FreeTemps.id => true
  | FreeTemps.seq f g | FreeTemps.par f g => x_free_scalars f && x_free_scalars g
  | FreeTemps.delete _ ty _ => if scalar_type ty is Some _ then true else false
  | _ => false
  end.

Definition x_item_effect (it : call_item) : xeffect :=
  match it with
  | CIfun e | CIobj _ e => xe_max XEread (x_effect e)
  | CIarg ty e => if scalar_type ty is Some _ then x_effect e else XEany
  | CImptr _ _ _ => XEany
  end.

(** The two alternatives of an [Achoice] start with the evaluations [f1] and
    [f2] ([plan2]), or with the two orders of the end of temporaries
    ([plan_free]). The machine does not make a [FreeTemps.par] now. In
    [plan_mptr], the first alternative starts with the object of <<.*>>, and
    the other one with the pointer to member. *)
Definition x_order_free (f1 f2 : focus) : bool :=
  match f1 , f2 with
  | Feval _ _ _ e1 , Feval _ _ _ e2 => xe_free (x_effect e1) (x_effect e2)
  | Farg _ _ it , Feval _ _ _ e => xe_free (x_item_effect it) (x_effect e)
  | Ffree _ (FreeTemps.seq f g) , Ffree _ _ => x_free_scalars f && x_free_scalars g
  | _ , _ => false
  end.

(** The split of [l] at the position [i]. *)
Definition x_split {A} (i : nat) (l : list A) : option (list A * A * list A) :=
  match skipn i l with
  | x :: post => Some (firstn i l, x, post)
  | nil => None
  end.

(** The position of the next pending item. An item without an effect comes
    first. If each item only reads, the order is free. *)
Definition x_pick (es : list xeffect) (s : rstate) : nat * rstate :=
  match list_find (fun e => (if e is XEconst then true else false) = true) es with
  | Some (i, _) => (i, s)
  | None =>
      if forallb (fun e => xe_free e e) es then (0, s)
      else let '(i, s) := x_choose (N.of_nat (length es)) s in (N.to_nat i, s)
  end.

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

  (** The frame [KFany_nan] has an effect only for a NaN. *)
  Definition any_nan (ty : type) (v : val) (K : list frame) : list frame :=
    if is_nan v then KFany_nan ty :: K else K.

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
        go (x_unop σ tu o t1 t w) (fun v' => (Fret (Rval v' free), any_nan t v' K))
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
    (* The permitted results are all NaNs of the type ([m_any_nan]). The
       runner takes the computed NaN, or the same with the other sign. *)
    | KFany_nan ty , Rval w free =>
        if is_nan w then
          let '(b, s) := x_sample (x_set_open s) in
          let w' := match x_unop σ (genv_tu σ) Uminus ty ty w with XOk w' => w' | _ => w end in
          XStep (Fret (Rval (if b then w' else w) free), K) s
        else XStep (Fret (Rval w free), K) s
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
                | Some x => XStep (Fblock tu ρ x.2, K) (RState m sw s.(rs_ch))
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
                                     end (Z.of_N va))) free), K) (x_set_open s)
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
    (* [plan_args] in the order [nd]: one pending item. *)
    | Fargs evaluation_order.nd tu ρ pending acc fin =>
        let '(i, s) := x_pick (x_item_effect <$> pending) s in
        match x_split i pending with
        | Some (pre, it, post) =>
            XStep (Farg tu ρ it, KFargs evaluation_order.nd tu ρ (pre ++ post) acc i fin :: K) s
        | None => XUnsupStop "runner: no pending argument"
        end
    | Fatom_args tu ρ ao ty pending acc =>
        let '(i, s) := x_pick (x_effect <$> pending) s in
        match x_split i pending with
        | Some (pre, e, post) =>
            XStep (Feval VCo tu ρ e, KFatom_arg tu ρ ao ty (pre ++ post) acc i :: K) s
        | None => XUnsupStop "runner: no pending argument"
        end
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
        if x_cmp_open σ m o w1 w2 then
          let '(i, s) := x_choose 2 s in
          XStep (Fret (Rval (Vbool (bool_decide (i = 1%N))) free), K) s
        else
          go (x_binop σ m tu o t1 t2 t w1 w2) (fun v' => (Fret (Rval v' free), any_nan t v' K))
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
    (* an operation that makes a new block *)
    let place (x : xmem -> xres (ptr * xmem)) (k : ptr -> cfg) :=
      let s := x_place s in
      xk (x s.(rs_mem)) (fun pm => (k pm.1, rs_set_mem s pm.2)) in
    match plan_c c with
    | Atau c' =>
        XStep c' (match c with
                  | (Fexec _ _ (Sswitch None None _ (Sseq b)), _) => RState m (b :: s.(rs_sw)) s.(rs_ch)
                  (* An exception leaves the condition of a <<switch>>. *)
                  | (Funwind _ _ _ _ FreeTemps.id, (KFswitch _ _ _ _ | KFswitch_sel _ _ _ _ _) :: _) =>
                      if c'.1 is Funwind _ _ _ _ _ then RState m (tl s.(rs_sw)) s.(rs_ch) else s
                  | _ => s
                  end)
    | Achoice c1 c2 =>
        if x_order_free c1.1 c2.1 then XStep c1 s
        else let '(i, s) := x_choose 2 s in XStep (if bool_decide (i = 0%N) then c1 else c2) s
    | Apure _ | Amem _ => xpure c s
    | Aload ty p k =>
        let s := if x_shows_load σ m ty p then x_set_open s else s in
        xk (x_load σ m ty p) (fun v => (k v, s))
    | Astore ty b p v c1 =>
        let s := if x_shows_store σ m p v then x_set_open s else s in
        xk (x_store σ m ty b p v) (fun m' => (c1, rs_set_mem s m'))
    | Aalloc ty k => place (fun m => x_alloc σ m ty) k
    | Afree ty p c1 => mem (x_free σ m ty p) c1
    | Aretag ty b b' p c1 => mem (x_retag σ m ty b b' p) c1
    | Aalloc_array ty n k => place (fun m => x_alloc_array σ m ty n) k
    | Aclaim_array ty n p c1 => mem (x_claim_array σ m ty n p) c1
    | Aalloc_obj ty k => place (fun m => x_alloc_obj σ m ty) k
    | Aclaim_obj ty p c1 => mem (x_claim_obj σ m ty p) c1
    | Acheck_obj ty p c1 => xk (x_check_obj σ m ty p) (fun _ => (c1, s))
    | Afree_obj ty p c1 => mem (x_free_obj σ m ty p) c1
    | Aabandon p c1 => mem (x_abandon σ m p) c1
    | Akeep_obj ty p c1 => mem (x_keep_obj σ m ty p) c1
    | Aopen_struct cls p c1 => mem (x_open_struct σ m cls p) c1
    | Aclose_struct cls p c1 => mem (x_close_struct σ m cls p) c1
    | Aident op cls p c1 => mem (x_identity σ m op cls p) c1
    | Aatom ty op k =>
        let p := match op with AOload p | AOstore p _ | AOxchg p _ | AOfetch _ _ _ _ p _ => p end in
        let s := if x_shows_load σ m ty p then x_set_open s else s in
        xk (x_atom m ty op) (fun mw => (k mw.2, rs_set_mem s mw.1))
    | Abf_store _ _ _ _ _ _ => XUnsupStop "a store to a bit-field"
    | Anew ty ps k => new (x_new_obj σ m ty ps) k
    | Aalloc_storage ak n k => place (fun m => x_alloc_storage σ m ak n) k
    | Afree_storage ak osz p c1 => mem (x_free_storage σ m ak osz p) c1
    | Aend_new md ty p k => new (x_end_new σ m md ty p) k
    | Aopen_union cls oi p c1 => mem (x_open_union σ m cls oi p) c1
    | Aclose_union cls p c1 => mem (x_close_union σ m cls p) c1
    | Acopy_union cls src dst c1 => mem (x_copy_union σ m cls src dst) c1
    | Astatic_set nm st c1 => mem (x_static_set σ m nm st) c1
    | Amem_fn f vs k =>
        let s := if x_shows_fn σ m f vs then x_set_open s else s in
        xk (x_mem_fn σ m f vs) (fun vm =>
          match f , vm.1 with
          (* C17 gives only the sign of the result. The runner takes the
             difference of the bytes, or 1 and -1. *)
          | (MFmemcmp | MFstrcmp | MFstrncmp) , Vint z =>
              if bool_decide (z = 0)%Z then (k vm.1, rs_set_mem s vm.2) else
              let '(i, s) := x_choose (if bool_decide (Z.abs z = 1)%Z then 1%N else 2%N) (x_set_open s) in
              (k (Vint (if bool_decide (i = 0%N) then z else Z.sgn z)), rs_set_mem s vm.2)
          | _ , _ => (k vm.1, rs_set_mem s vm.2)
          end)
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
