(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * The two variants of the machine of [model/opsem/machine.v]

Claude wrote this file.

Each example computes the action of one configuration ([plan]), or gives the
steps of one action ([run]), for the incomplete machine
([incomplete_machine], [complete = false]) and for the complete machine
([complete_machine], [complete = true]). There is at least one example for
each kind of place where the incomplete machine loops:

- C++ behavior that no variant models ([Agap]);
- C++ behavior that only the complete machine models ([Adiff]);
- an AST that is not well typed ([Atyped]);
- resource exhaustion (the same loop in the two variants);
- code without a body ([enter_code]);
- a step that the memory decides ([or_incomplete]);
- a state that the machine does not expect.

The examples have no proof script that uses the logic: [reflexivity] and
[done] show that the two variants are terms that compute. *)
Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.dispatch.
Require Import skylabs.lang.cpp.model.opsem.machine.

#[local] Open Scope free_scope.

Section variants.
  Context {MM : MachineMem} (σ : genv).
  Context (tu : translation_unit) (ρ : region) (K : list frame).

  #[local] Notation plan_i := (plan (CF:=incomplete_machine) σ) (only parsing).
  #[local] Notation plan_c := (plan (CF:=complete_machine) σ) (only parsing).
  #[local] Notation run_i := (run (CF:=incomplete_machine) σ) (only parsing).
  #[local] Notation run_c := (run (CF:=complete_machine) σ) (only parsing).

  (** ** The default variant is the incomplete machine *)

  Example default_variant : plan σ = plan_i.
  Proof. reflexivity. Qed.

  (** ** C++ behavior that no variant models

      An <<asm>> statement: the incomplete machine loops. The complete
      machine stops.
      The stop is not a loop, not a result, and not the
      action of undefined behavior ([Astuck]). *)

  Example asm_incomplete a v i o c : plan_i (Fexec tu ρ (Sasm a v i o c), K) = Aloop.
  Proof. reflexivity. Qed.

  Example asm_complete a v i o c :
    plan_c (Fexec tu ρ (Sasm a v i o c), K) = Aunsupported.
  Proof. reflexivity. Qed.

  (** A temporary whose lifetime a declaration extends: only the complete
      machine has steps. The temporary is made as for [Ematerialize_temp].
      At the end of its initialization, its destruction goes to the frame
      of the declaration, after the destruction of the variable. *)

  Example extended_temp_incomplete e o :
    plan_i (Feval VCl tu ρ (Eextended_temp e Lvalue o), K) = Aloop.
  Proof. reflexivity. Qed.

  Example extended_temp_member e :
    plan_c (Feval VCl tu ρ (Eextended_temp e Lvalue temp_owner.Member), K) = Aunsupported.
  Proof. reflexivity. Qed.

  Example extended_temp_attach p free f :
    plan_c (Fret (Rtemps f),
            KFext Tint p temp_owner.Automatic :: KFclean tu :: KFdecl tu ρ free :: K) =
    Atau (Fret (Rloc p (ext_mark Tint p >*> f)),
          KFclean tu :: KFdecl_ext tu ρ free (FreeTemps.delete None Tint p) :: K).
  Proof. reflexivity. Qed.

  (** A member of reference type of an aggregate. *)
  Example extended_temp_aggregate p f its q ty :
    plan_c (Fret (Rtemps f),
            KFext Tint p temp_owner.Automatic :: KFinit_ref Tint q :: KFeach tu ρ its f ::
              KFno_unwind :: KFinit_clean tu :: KFdecl tu ρ (FreeTemps.delete None ty q) :: K) =
    Atau (Fret (Rloc p (ext_mark Tint p >*> f)),
          KFinit_ref Tint q :: KFeach tu ρ its f :: KFno_unwind :: KFinit_clean tu ::
            KFdecl_ext tu ρ (FreeTemps.delete None ty q) (FreeTemps.delete None Tint p) :: K).
  Proof. reflexivity. Qed.

  (** The mark of the temporary among the usual temporaries has no effect at the
      end of the full-expression. In the unwinding, the temporary is destroyed
      there, or never (Clang). In both cases, the frame of the declaration does
      not have it after that. *)
  Example extended_temp_mark_normal p d ext :
    plan_c (Ffree tu (ext_mark Tint p), KFret (Renv ρ d) :: KFdecl_ext tu ρ d ext :: K) =
    Atau (Fret Rdone, KFret (Renv ρ d) :: KFdecl_ext tu ρ d ext :: K).
  Proof. reflexivity. Qed.

  Example extended_temp_mark_unwind x p d :
    let del := FreeTemps.delete None Tint p in
    let K' ext := KFthen (Ffree tu d) :: KFunwind tu Tint x false FreeTemps.id ::
                    KFdecl_ext tu ρ d ext :: K in
    plan_c (Ffree tu (ext_mark Tint p), K' del) =
    Achoice (Ffree tu del, K' FreeTemps.id) (Fret Rdone, K' FreeTemps.id).
  Proof. cbn. by rewrite bool_decide_true. Qed.

  (** The unwinding of an array with the temporaries [f] between two elements: in
      the reverse order, as C++ says, or the temporaries first (Clang, GCC). For
      an aggregate, only in the reverse order. *)
  Example array_unwind_order x q t ty2 cur :
    let o i := PTobj (q .[ ty2 ! i ]) ty2 in
    let f := PTfree (FreeTemps.delete None Tint t) in
    let K' := KFunwind tu Tint x false FreeTemps.id :: K in
    plan_unwind σ tu Tint x false (KFparts tu true [o 1%Z; f; o 0%Z] cur) K =
    Achoice (Fparts tu [o 1%Z; f; o 0%Z], K') (Fparts tu [f; o 1%Z; o 0%Z], K') /\
    plan_unwind σ tu Tint x false (KFparts tu false [o 1%Z; f; o 0%Z] cur) K =
    Atau (Fparts tu [o 1%Z; f; o 0%Z], K').
  Proof. split; destruct cur; reflexivity. Qed.

  (** The destructor of a usual temporary throws after the variable is complete:
      the temporary at [p1] has no mark in the remaining list [g], so it is
      destroyed with the variable. That at [p2] is destroyed at its mark. Or both
      are destroyed with the variable (GCC). *)
  Example extended_temp_late_unwind x p1 p2 d :
    p1 <> p2 ->
    let del p := FreeTemps.delete None Tint p in
    let g := KFthen (Ffree tu (ext_mark Tint p2)) in
    let u := Funwind tu Tint x true FreeTemps.id in
    plan_complete_obj σ tu Tint x [g]
      (KFret (Rtemps FreeTemps.id) :: KFdecl_ext tu ρ d (del p1 >*> del p2) :: nil) =
    Some (Achoice
      (u, [KFdecl_ext tu ρ d (del p1 >*> FreeTemps.id); g; KFaddfree FreeTemps.id;
           KFdecl_ext tu ρ FreeTemps.id (FreeTemps.id >*> del p2)])
      (u, [KFdecl_ext tu ρ d (del p1 >*> del p2); g; KFaddfree FreeTemps.id])).
  Proof.
    intros Hne. cbn. rewrite (bool_decide_true (p2 ∈ [p2])); [|by apply list_elem_of_here].
    rewrite (bool_decide_false (p1 ∈ [p2])); [reflexivity|]. by rewrite list_elem_of_singleton.
  Qed.

  Example extended_temp_decl_end free ext frees :
    plan_c (Fret (Rtemps frees), KFdecl_ext tu ρ free ext :: K) =
    Atau (Ffree tu frees, KFret (Renv ρ (ext_free free ext)) :: K).
  Proof. reflexivity. Qed.

  Example extended_temp_static p f nm q :
    let K0 := KFinit_ref Tint q :: KFstatic nm ρ :: K in
    plan_c (Fret (Rtemps f), KFext Tint p temp_owner.Static :: K0) = Atau (Fret (Rloc p f), K0).
  Proof. reflexivity. Qed.

  (** GCC destroys some of these temporaries at the end of the
      full-expression. The machine can do both for a member of an object that
      an explicit cast gives ([static_cast<const T &>(T{1}).id]), and in a branch
      of a conditional expression of class type. It cannot do so if the
      reference binds to the result of the cast. *)
  Example extended_temp_early p f free nm m ty :
    let K0 := KFdecl tu ρ free :: K in
    let K1 := KFcast_ref :: KFmember nm m ty :: KFinit_ref Tint p :: K0 in
    let del := FreeTemps.delete None Tint p in
    plan_c (Fret (Rtemps f), KFext Tint p temp_owner.Automatic :: K1) =
    Achoice (Fret (Rloc p (ext_mark Tint p >*> f)),
             KFcast_ref :: KFmember nm m ty :: KFinit_ref Tint p :: KFdecl_ext tu ρ free del :: K)
            (Fret (Rloc p (del >*> f)), K1).
  Proof. reflexivity. Qed.

  Example ext_early_shapes p f free nm m ty :
    let K0 := KFdecl tu ρ free :: K in
    ext_early false (KFcast_ref :: KFinit_ref ty p :: K0) = false /\
    ext_early false (KFmember nm m ty :: KFinit_ref ty p :: K0) = false /\
    ext_early false (KFcast_ref :: KFaddfree f :: KFinit_ref ty p :: K0) = false /\
    ext_early false (KFinit_ref ty p :: KFinit_addfree f :: K0) = true.
  Proof. repeat split; reflexivity. Qed.

  (** The order of the variable and the temporaries: both if the variable is
      an object. *)
  Example extended_temp_order p f t t0 x :
    ext_free (FreeTemps.delete x (Tref t) p) f = FreeTemps.seq (FreeTemps.delete x (Tref t) p) f /\
    ext_free (FreeTemps.delete x (Tnamed t0) p) f =
      FreeTemps.par (FreeTemps.delete x (Tnamed t0) p) f.
  Proof. split; reflexivity. Qed.

  (** In the filler of an array, or not in the initializer of a
      declaration: no step. *)
  Example extended_temp_filler p f free ety q es i f' :
    plan_c (Fret (Rtemps f),
            KFext Tint p temp_owner.Automatic :: KFinit_clean tu ::
              KFinitlist tu ρ ety q es i f' :: KFdecl tu ρ free :: K) =
    Aunsupported.
  Proof. reflexivity. Qed.

  Example extended_temp_no_decl p f s :
    plan_c (Fret (Rtemps f), KFext Tint p temp_owner.Automatic :: KFseq tu ρ s :: K) =
    Aunsupported.
  Proof. reflexivity. Qed.

  (** Exceptions: only the complete machine throws. The incomplete machine
      loops at a throw-expression, and runs a try-block without its handlers
      ([wp_try]); the complete machine keeps them in a frame. *)

  Example throw_incomplete ty x e : plan_i (Feval VCo tu ρ (Ethrow ty x e), K) = Aloop.
  Proof. reflexivity. Qed.

  Example throw_complete x e :
    plan_c (Feval VCo tu ρ (Ethrow Tint x e), K) =
    Aalloc Tint (fun p => (Finitialize tu ρ Tint p e, KFthrow tu Tint p :: K)).
  Proof. reflexivity. Qed.

  (** The unwinding starts only if the compiler flags give the code for it. *)
  Example throw_unwind p free :
    tu.(abi).(abi.exceptions) = true -> tu.(abi).(abi.unwind) = true ->
    plan_c (Fret (Rtemps free), KFthrow tu Tint p :: K) =
    Atau (Funwind tu Tint p false free, K).
  Proof. by rewrite /= /can_unwind => -> ->. Qed.

  Example throw_no_unwind p free :
    tu.(abi).(abi.unwind) = false ->
    plan_c (Fret (Rtemps free), KFthrow tu Tint p :: K) = Aunsupported.
  Proof. by rewrite /= /can_unwind andb_comm => ->. Qed.

  Example try_incomplete s hs :
    plan_i (Fexec tu ρ (Stry false s hs), K) = Atau (Fexec tu ρ s, K).
  Proof. reflexivity. Qed.

  Example try_complete s hs :
    plan_c (Fexec tu ρ (Stry false s hs), K) =
    Atau (Fexec tu ρ s, KFtry tu ρ false hs :: K).
  Proof. reflexivity. Qed.

  (** The unwinding destroys the variables of a scope. It starts only if a
      handler of the frames matches. *)
  Example unwind_scope p free s :
    let K := KFtry tu ρ false [Hcatch_all s] :: K in
    plan_c (Funwind tu Tint p false FreeTemps.id, KFscope tu free :: K) =
    Atau (Funwind tu Tint p false free, K).
  Proof. reflexivity. Qed.

  (** A frame without objects does not stop the unwinding: here, the frame of
      a floating-point conversion whose operand throws. *)
  Example unwind_any_nan p ty s :
    let K := KFtry tu ρ false [Hcatch_all s] :: K in
    plan_c (Funwind tu Tint p false FreeTemps.id, KFany_nan ty :: K) =
    Atau (Funwind tu Tint p false FreeTemps.id, K).
  Proof. reflexivity. Qed.

  (** The storage of an object in initialization ends without a call of its
      destructor. *)
  Example unwind_decl p x q ty s :
    let K := KFtry tu ρ false [Hcatch_all s] :: K in
    plan_c (Funwind tu Tint p false FreeTemps.id,
            KFdecl tu ρ (FreeTemps.delete x ty q) :: K) =
    Aabandon q (Funwind tu Tint p false FreeTemps.id, K).
  Proof. reflexivity. Qed.

  (** A handler of another type does not match; <<catch (...)>> matches. *)
  Example unwind_handlers p x e s1 s2 :
    plan_c (Funwind tu Tint p false FreeTemps.id,
            KFtry tu ρ false [Hcatch x Tbool e s1; Hcatch_all s2] :: K) =
    Atau (Fexec tu ρ s2, KFhandler tu Tint p false :: K).
  Proof. reflexivity. Qed.

  (** A delete-expression calls the deallocation function also if the
      destructor threw. *)
  Example unwind_delete op t sz q p s :
    let K := KFtry tu ρ false [Hcatch_all s] :: K in
    plan_c (Funwind tu Tint p false FreeTemps.id, KFthen (Fdealloc op t sz q Rdone) :: K) =
    Atau (Fdealloc op t sz q Rdone, KFunwind tu Tint p false FreeTemps.id :: K).
  Proof. reflexivity. Qed.

  Example unwind_va_arg p s :
    let K := KFtry tu ρ false [Hcatch_all s] :: K in
    plan_c (Funwind tu Tint p false FreeTemps.id, KFva_arg false Tint :: K) =
    Atau (Funwind tu Tint p false FreeTemps.id, K).
  Proof. reflexivity. Qed.

  (** Without such a handler, the machine calls <<std::terminate>> and does not
      destroy the variables. *)
  Example unwind_noexcept p free x e s :
    let K := KFscope tu free :: KFtry tu ρ false [Hcatch x Tbool e s] :: KFnoexcept :: K in
    plan_c (Funwind tu Tint p false FreeTemps.id, K) = Atau (Fterminate, K).
  Proof. reflexivity. Qed.

  (** A temporary of the initializer of a handler parameter throws: the handler
      is active, and the exception goes on ([except.handle]/9). *)
  Example unwind_handler_param p t ρ' f g q s1 s2 :
    let K := KFhandler tu t q false :: KFtry tu ρ false [Hcatch_all s2] :: K in
    plan_c (Funwind tu Tint p false FreeTemps.id, KFret (Renv ρ' f) :: KFcatch tu s1 :: K) =
      Atau (Funwind tu Tint p false f, K) /\
    plan_c (Funwind tu Tint p false FreeTemps.id, KFdecl tu ρ g :: KFcatch tu s1 :: K) =
      Atau (Fterminate, KFdecl tu ρ g :: KFcatch tu s1 :: K).
  Proof. split; reflexivity. Qed.

  (** If the machine does not know if the handler matches, it does not start
      the unwinding. *)
  Example unwind_unknown_match p free x e s :
    let t := Tptr (Tfunction (FunctionType Tvoid nil)) in
    let K := KFscope tu free :: KFtry tu ρ false [Hcatch x t e s] :: [] in
    plan_c (Funwind tu t p false FreeTemps.id, K) = Atau (Fterminate, K).
  Proof. reflexivity. Qed.

  (** A function with an unknown exception specification. *)
  Example unknown_exception_spec f :
    f.(f_exception) = exception_spec.Unknown ->
    noexcept_frames (CF:=complete_machine) (Ofunction f) K = KFno_unwind :: K.
  Proof. by rewrite /noexcept_frames /can_throw /= => ->. Qed.

  Example unwind_no_handler p :
    plan_c (Funwind tu Tint p false FreeTemps.id, []) = Atau (Fterminate, []).
  Proof. reflexivity. Qed.

  Example terminate_complete : plan_c (Fterminate, K) = Aunsupported.
  Proof. reflexivity. Qed.

  (** An explicit cast to a reference, if one of the types has the alignment
      of a typedef: only the complete machine has a step that checks the
      alignment of the object at the cast ([KFthis], [mem_ref]). *)
  Example align_cast_complete x st t' :
    let e := Ecast (Cnoop (Tref (Tconst (Trealigned 64 Tint)))) (Evar x Tint) in
    align_frames (CF:=complete_machine) e K = KFthis (Trealigned 64 Tint) :: KFcast_ref :: K /\
    (type_of e = t' ->
     plan_c (Feval VCl tu ρ (Eexplicit_cast st t' e), K) =
     Atau (Feval VCl tu ρ e, KFthis (Trealigned 64 Tint) :: KFcast_ref :: K)).
  Proof. split; [reflexivity|]. move=> <-. reflexivity. Qed.

  Example align_cast_incomplete e : align_frames (CF:=incomplete_machine) e K = K.
  Proof. reflexivity. Qed.

  Example align_cast_natural x :
    let e := Evar x (Trealigned 1 Tint) in
    align_frames (CF:=complete_machine)
      (Ecast (Cnoop (Tref Tint)) (Ecast (Cnoop (Tref (Tconst Tint))) e)) K =
    KFthis Tint :: KFcast_ref :: K.
  Proof. reflexivity. Qed.

  (** The read of an indeterminate value of an enumeration type. *)
  Example read_enum :
    read_checked (CF:=complete_machine) (Tenum "E") = true /\
    read_checked (CF:=complete_machine) (Tenum "std::byte") = false /\
    read_checked (CF:=complete_machine) (Tenum "std::__1::byte") = false /\
    read_checked (CF:=incomplete_machine) (Tenum "E") = false.
  Proof. split_and!; reflexivity. Qed.

  (** The same cast without an [Eexplicit_cast]: the program binds a reference
      later, or only reads the object. *)
  Example align_cast_implicit x :
    let e := Evar x (Trealigned 1 Tint) in
    plan_c (Feval VCl tu ρ (Ecast (Cnoop (Tref Tint)) e), K) = Atau (Feval VCl tu ρ e, K).
  Proof. reflexivity. Qed.

  (** A cast between values whose types differ only in such an alignment. *)
  Example align_cast_value x :
    let e := Ecast (Cnoop (Tptr (Tptr Tint)))
               (Ecast Cl2r (Evar x (Tptr (Tptr (Trealigned 64 Tint))))) in
    plan_c (Feval VCo tu ρ e, K) =
    Atau (Feval VCo tu ρ (Ecast Cl2r (Evar x (Tptr (Tptr (Trealigned 64 Tint))))), K).
  Proof. reflexivity. Qed.

  Example const_cast_no_check x :
    let e := Ecast (Cnoop (Tref (Tconst Tint))) (Evar x Tint) in
    plan_c (Feval VCl tu ρ e, K) = Atau (Feval VCl tu ρ (Evar x Tint), K).
  Proof. reflexivity. Qed.

  (** *** <<goto>>

      Both machines run it. The statement ends with [Goto l]. The frame of the
      rest of a block, or the frame of the labels that a block went past, runs
      the block from the target. *)

  Example goto_step CF :
    let K := KFseq tu ρ [Slabeled "l"%pstring Sbreak] :: K in
    plan (CF:=CF) σ (Fexec tu ρ (Sgoto "l"%pstring), K) =
    Atau (Fret (Rstmt (Goto "l"%pstring)), K).
  Proof. reflexivity. Qed.

  Example goto_forward CF :
    plan (CF:=CF) σ
      (Fret (Rstmt (Goto "l"%pstring)),
       KFseq tu ρ [Sbreak; Slabeled "l"%pstring Scontinue] :: K) =
    Atau (Fexec tu ρ (Sseq [Slabeled "l"%pstring Scontinue]), K).
  Proof. reflexivity. Qed.

  Example goto_backward CF :
    plan (CF:=CF) σ
      (Fret (Rstmt (Goto "l"%pstring)),
       KFlabels tu ρ ["l"%pstring] [Slabeled "l"%pstring Scontinue] :: K) =
    Atau (Fexec tu ρ (Sseq [Sgoto "l"%pstring; Slabeled "l"%pstring Scontinue]), K).
  Proof. reflexivity. Qed.

  (** A jump into the body of a loop: the frame of the loop is under the
      statement with the label, so the test runs after the body. *)
  Example goto_into_loop CF e :
    let loop := Swhile None e (Slabeled "l"%pstring Scontinue) in
    plan (CF:=CF) σ (Fret (Rstmt (Goto "l"%pstring)), KFseq tu ρ [loop] :: K) =
    Atau (Fexec tu ρ (Slabeled "l"%pstring Scontinue),
          KFloop tu ρ loop :: KFseq tu ρ [] :: KFlabels tu ρ ["l"%pstring] [loop] :: K).
  Proof. reflexivity. Qed.

  (** A jump into a nested block is a jump forward in that block. *)
  Example goto_into_block CF ss :
    let block := Sseq [Sbreak; Slabeled "l"%pstring Scontinue] in
    plan (CF:=CF) σ (Fret (Rstmt (Goto "l"%pstring)), KFseq tu ρ (block :: ss) :: K) =
    Atau (Fexec tu ρ (Sseq [Sgoto "l"%pstring; Sbreak; Slabeled "l"%pstring Scontinue]),
          KFseq tu ρ ss :: KFlabels tu ρ ["l"%pstring] (block :: ss) :: K).
  Proof. reflexivity. Qed.

  (** A jump past a declaration without an initializer: the machine makes
      the variable, then the jump goes on in its scope. *)
  Example goto_past_decl CF x :
    plan (CF:=CF) σ
      (Fret (Rstmt (Goto "l"%pstring)),
       KFseq tu ρ [Sdecl [Dvar x Tint None]; Slabeled "l"%pstring Scontinue] :: K) =
    Atau (Fexec tu ρ (Sseq [Sdecl [Dvar x Tint None]; Sgoto "l"%pstring;
                            Slabeled "l"%pstring Scontinue]), K).
  Proof. reflexivity. Qed.

  (** The machine does not model a jump past a declaration with an
      initializer: the <<goto>> leaves the block. *)
  Example goto_past_init CF x e :
    plan (CF:=CF) σ
      (Fret (Rstmt (Goto "l"%pstring)),
       KFseq tu ρ [Sdecl [Dvar x Tint (Some e)]; Slabeled "l"%pstring Scontinue] :: K) =
    Atau (Fret (Rstmt (Goto "l"%pstring)), K).
  Proof. reflexivity. Qed.

  (** A jump goes into the body of a <<switch>> whose cases are items of the
      body. *)
  Example goto_into_switch CF e :
    let body := [Scase (Exact 0); Slabeled "l"%pstring Sbreak] in
    let sw := Sswitch None None e (Sseq body) in
    plan (CF:=CF) σ (Fret (Rstmt (Goto "l"%pstring)), KFseq tu ρ [sw] :: K) =
    Atau (Fexec tu ρ (Sseq (Sgoto "l"%pstring :: body)),
          KFswitch_body :: KFseq tu ρ [] :: KFlabels tu ρ ["l"%pstring] [sw] :: K).
  Proof. reflexivity. Qed.

  (** The body of a <<switch>> runs from a <<case>>. The frame of the labels of
      the body is under it, for a jump back to a label before that <<case>>. *)
  Example switch_labels CF e :
    let body := [Scase (Exact 0); Slabeled "l"%pstring Sbreak; Scase (Exact 1);
                 Sgoto "l"%pstring] in
    exists cases,
      plan (CF:=CF) σ (Fexec tu ρ (Sswitch None None e (Sseq body)), K) =
      Atau (Feval VCo tu ρ e,
            KFswitch (type_of e) tu ρ cases :: KFswitch_body ::
            KFlabels tu ρ ["l"%pstring] body :: KFswitch_body :: K).
  Proof. by eexists. Qed.

  (** The machine has no step from a <<goto>> whose target it does not find in
      the function: the incomplete machine loops, and the complete machine
      stops. *)
  Definition goto_stops K : Prop :=
    plan_i (Fexec tu ρ (Sgoto "l"%pstring), K) = Aloop /\
    plan_c (Fexec tu ρ (Sgoto "l"%pstring), K) = Aunsupported.

  (** [{ int y; goto l; int x = e; l: break; }]: the jump out of the scope does
      not find the label in the block again. *)
  Example goto_past_init_stop x y e :
    let ss := [Sdecl [Dvar x Tint (Some e)]; Slabeled "l"%pstring Sbreak] in
    goto_stops
      (KFseq tu ρ ss :: KFscope tu FreeTemps.id ::
       label_frames tu ρ (Sdecl [Dvar y Tint None]) (Sgoto "l"%pstring :: ss)
         (KFcall Tint nil :: K)).
  Proof. done. Qed.

  (** [goto l; <unsupported>; l: break;]: the jump stays in its block, so the
      unsupported statement is not the declaration of a local label [l]. *)
  Example goto_past_unsupported CF u :
    plan (CF:=CF) σ
      (Fret (Rstmt (Goto "l"%pstring)),
       KFseq tu ρ [Sunsupported u; Slabeled "l"%pstring Sbreak] :: K) =
    Atau (Fexec tu ρ (Sseq [Slabeled "l"%pstring Sbreak]), K).
  Proof. reflexivity. Qed.

  (** The branch of an <<if>> can be a declaration. *)
  Example branch_decl d :
    plan_c (Fexec tu ρ (Sdecl d), K) = Atau (Fblock tu ρ [Sdecl d], K).
  Proof. reflexivity. Qed.
  Example branch_decl_incomplete d : plan_i (Fexec tu ρ (Sdecl d), K) = Aloop.
  Proof. reflexivity. Qed.

  (** A jump past the declaration [k: int x;]: a later <<goto k>> finds it. *)
  Example goto_past_labeled_decl CF x :
    let ss := [Slabeled "k"%pstring (Sdecl [Dvar x Tint None]); Slabeled "l"%pstring Scontinue] in
    plan (CF:=CF) σ (Fret (Rstmt (Goto "l"%pstring)), KFseq tu ρ ss :: K) =
    Atau (Fexec tu ρ (Sseq [Sdecl [Dvar x Tint None]; Sgoto "l"%pstring;
                            Slabeled "l"%pstring Scontinue]),
          KFlabels tu ρ ["k"%pstring] ss :: K).
  Proof. reflexivity. Qed.

  (** [{ __label__ l; l: continue; } l: break;]: the jump goes to the label
      of the function, not to the local label. *)
  Example goto_local_label CF :
    let inner := Sseq [Sunsupported "__label__ l"%pstring; Slabeled "l"%pstring Scontinue] in
    plan (CF:=CF) σ
      (Fret (Rstmt (Goto "l"%pstring)),
       KFseq tu ρ [inner; Slabeled "l"%pstring Sbreak] :: K) =
    Atau (Fexec tu ρ (Sseq [Slabeled "l"%pstring Sbreak]), K).
  Proof. reflexivity. Qed.

  Example block_frames CF s ss :
    plan (CF:=CF) σ (Fblock tu ρ (Slabeled "l"%pstring (Sexpr s) :: ss), K) =
    Atau (Fexec tu ρ (Slabeled "l"%pstring (Sexpr s)),
          KFseq tu ρ ss ::
          KFlabels tu ρ ["l"%pstring] (Slabeled "l"%pstring (Sexpr s) :: ss) :: K).
  Proof. reflexivity. Qed.

  (** The destructor of a local variable throws in a <<return>>, and the older
      variables [g] are not destroyed: the result object at [q] is destroyed
      before them ([except.ctor]/2). *)
  Example unwind_return p q g s :
    let K' := KFcall (Tnamed "C") [] :: KFtry tu ρ false [Hcatch_all s] :: K in
    plan_c (Funwind tu Tint p false FreeTemps.id,
            KFthen (Ffree tu g) :: KFret (Rstmt (ReturnVal q)) :: K') =
    Atau (Fparts tu [PTobj q (Tnamed "C")],
          KFunwind tu Tint p false FreeTemps.id :: KFthen (Ffree tu g) :: KFreturn tu q :: K').
  Proof. reflexivity. Qed.

  (** The same for a variable with the destruction [f] and the older
      temporaries [g] of its initializer. *)
  Example unwind_variable p ρ' f g s :
    let K' := KFscope tu g :: KFtry tu ρ false [Hcatch_all s] :: K in
    plan_c (Funwind tu Tint p false FreeTemps.id,
            KFthen (Ffree tu g) :: KFret (Renv ρ' f) :: K') =
    Atau (Funwind tu Tint p false f, KFthen (Ffree tu g) :: K').
  Proof. reflexivity. Qed.

  (** [throw;] in the initialization of the parameter of a handler: the new
      handler, for the exception at [p], is not active yet. The current
      exception is the one at [q]. In the body of the handler, it is the one
      at [p]. *)
  Example rethrow_in_parameter t p q s b b' :
    plan_c (Feval VCo tu ρ Erethrow,
            KFdiscard :: KFcatch tu s :: KFhandler tu t p b :: KFhandler tu t q b' :: K) =
    Atau (Funwind tu t q false FreeTemps.id,
          KFdiscard :: KFcatch tu s :: KFhandler tu t p b :: KFhandler tu t q b' :: K).
  Proof. reflexivity. Qed.

  (** The parameter is complete, and a destructor of a temporary of its
      initializer runs [throw;]: the new handler is active. *)
  Example rethrow_after_parameter t p q s b b' f g :
    plan_c (Feval VCo tu ρ Erethrow,
            KFret (Rtemps f) :: KFdecl tu ρ g :: KFcatch tu s :: KFhandler tu t p b ::
              KFhandler tu t q b' :: K) =
    Atau (Funwind tu t p false FreeTemps.id,
          KFret (Rtemps f) :: KFdecl tu ρ g :: KFcatch tu s :: KFhandler tu t p b ::
            KFhandler tu t q b' :: K).
  Proof. reflexivity. Qed.

  Example rethrow_in_body t p q s b b' :
    plan_c (Feval VCo tu ρ Erethrow,
            KFdiscard :: KFseq tu ρ s :: KFhandler tu t p b :: KFhandler tu t q b' :: K) =
    Atau (Funwind tu t p false FreeTemps.id,
          KFdiscard :: KFseq tu ρ s :: KFhandler tu t p b :: KFhandler tu t q b' :: K).
  Proof. reflexivity. Qed.

  (** A qualification conversion below a pointer to member. *)
  Example catch_member_pointer p :
    let m q := Tmember_pointer (Tnamed "A") (Tqualified q Tint) in
    let ety := Tptr (Tmember_pointer (Tnamed "A") Tint) in
    let v := Ecast Cl2r (Eopaque_ref 0 (Tref ety)) in
    catch_type σ (Tptr (Tconst (m QC))) ety p =
      CMyes p (Ecast (Cnoop (Tptr (Tconst (m QC)))) v) /\
    catch_type σ (Tptr (m QC)) ety p = CMno.
  Proof. split; reflexivity. Qed.

  (** A typedef with qualifiers names the same class: [S] in a typedef for
      <<const S>>. The machine does not go to the next handler. *)
  Example catch_member_pointer_class p :
    let m c q := Tmember_pointer c (Tqualified q Tint) in
    let ety := Tmember_pointer (Tnamed "S") Tint in
    let cs := Tconst (Tnamed "S") in
    catch_type σ (Tmember_pointer cs Tint) ety p = CMgap /\
    catch_type σ (m cs QC) ety p = CMgap /\
    catch_type σ (Tref (Tmember_pointer cs Tint)) ety p = CMgap /\
    catch_type σ (m (Tnamed "S") QC) (Tmember_pointer cs Tint) p = CMgap /\
    catch_type σ (m (Tconst (Tnamed "T")) QC) ety p = CMno /\
    catch_type σ (m (Tnamed "S") QC) (Trealigned 16 ety) p = CMgap.
  Proof. split_and!; reflexivity. Qed.

  Example catch_void_pointer p :
    catch_type σ (Tptr Tvoid) (Tptr (Tconst (Tmember_pointer (Tnamed "A") Tint))) p = CMno.
  Proof. reflexivity. Qed.

  (** The same pointer type, written with a typedef of an array type. *)
  Example catch_array_alias p :
    catch_type σ (Tref (Tptr (Tconst (Tarray Tint 2)))) (Tptr (Tarray (Tconst Tint) 2)) p = CMgap.
  Proof. reflexivity. Qed.

  (** A typedef with an alignment names the same type. *)
  Example catch_aligned_pointer p :
    let ety := Tptr (Trealigned 1 Tint) in
    let v := Ecast Cl2r (Eopaque_ref 0 (Tref ety)) in
    catch_type σ (Tptr Tint) ety p = CMyes p (Ecast (Cbitcast (Tptr Tint)) v) /\
    catch_type σ (Tptr Tlong) ety p = CMno /\
    catch_type σ (Tptr (Tattributed [attr.Other "MayAlias" ""] Tint)) (Tptr Tint) p = CMgap.
  Proof. split_and!; reflexivity. Qed.

  (** Types of different kinds do not match, with each attribute. *)
  Example catch_other_kind p :
    let ma := [attr.Other "MayAlias" ""] in
    catch_type σ (Tptr (Tattributed ma Tint)) Tint p = CMno /\
    catch_type σ (Trealigned 1 Tint) Tdouble p = CMno /\
    catch_type σ (Trealigned 1 Tint) Tint p = CMgap.
  Proof. split_and!; reflexivity. Qed.

  (** Pointers to functions: the AST does not have <<noexcept>>. *)
  Example catch_function_pointer p :
    let t := Tptr (Tfunction (FunctionType Tvoid nil)) in
    catch_type σ t t p = CMgap.
  Proof. reflexivity. Qed.

  Example unsupported_focus : plan_c (Funsupported, K) = Aunsupported.
  Proof. reflexivity. Qed.

  Example unsupported_no_step c m c' m' : ~ run_c Aunsupported c m c' m'.
  Proof. by case. Qed.

  Example unsupported_is_not_stuck : Aunsupported <> Astuck.
  Proof. by []. Qed.

  (** ** C++ behavior that only the complete machine models *)

  (** <<int *p{};>>: the null pointer. *)
  Example null_init_incomplete :
    plan_i (Feval VCo tu ρ (Einitlist nil None (Tptr Tint)), K) = Aloop.
  Proof. reflexivity. Qed.

  Example null_init_complete :
    plan_c (Feval VCo tu ρ (Einitlist nil None (Tptr Tint)), K) =
    Atyped (CF:=complete_machine) (has_type_prop (Vptr nullptr) (Tptr Tint))
      (Fret (Rval (Vptr nullptr) 1), K).
  Proof. reflexivity. Qed.

  (** <<double{e}>>: the value of [e]. *)
  Example float_init_incomplete e :
    type_of e = Tdouble ->
    plan_i (Feval VCo tu ρ (Einitlist (e :: nil) None Tdouble), K) = Aloop.
  Proof. move=> He. by rewrite /= /static_ok /= He. Qed.

  Example float_init_complete e :
    type_of e = Tdouble ->
    plan_c (Feval VCo tu ρ (Einitlist (e :: nil) None Tdouble), K) =
    Atau (Feval VCo tu ρ e, K).
  Proof. move=> He. by rewrite /= /static_ok /= /Adiff /ty_eq /= He. Qed.

  (** The end of a function whose result type is <<const void>>. *)
  Example const_void_incomplete :
    plan_i (Fret Rdone, KFcallee (Tqualified QC Tvoid) Normal :: K) = Aloop.
  Proof. reflexivity. Qed.

  Example const_void_complete :
    plan_c (Fret Rdone, KFcallee (Tqualified QC Tvoid) Normal :: K) =
    Aalloc Tvoid (fun p => (Fret Rdone, KFcallee (Tqualified QC Tvoid) (ReturnVal p) :: K)).
  Proof. reflexivity. Qed.

  (** A user-defined conversion as the initializer of a class object: the
      initializer is the operand. *)
  Example init_cast_incomplete ty p e :
    plan_i (Finit tu ρ ty p (Ecast Cuser e), K) = Aloop.
  Proof. reflexivity. Qed.

  Example init_cast_complete ty p e :
    plan_c (Finit tu ρ ty p (Ecast Cuser e), K) = Atau (Finit tu ρ ty p e, K).
  Proof. reflexivity. Qed.

  (** The number of copies depends on the compiler: the complete machine makes
      the choice of Clang, and the logic has no rule. *)
  Example init_overlapping_incomplete ty p e :
    plan_i (Finit tu ρ ty p (Eoverlapping_init e), K) = Aloop.
  Proof. reflexivity. Qed.

  Example init_overlapping_complete ty p e :
    plan_c (Finit tu ρ ty p (Eoverlapping_init e), K) = Atau (Finit tu ρ ty p e, K).
  Proof. reflexivity. Qed.

  (** The same for a base class with virtual bases. *)
  Example base_overlapping_complete b p e :
    plan_c (Fbase_ctor tu ρ b p (Eoverlapping_init e), K) = Atau (Fbase_ctor tu ρ b p e, K).
  Proof. reflexivity. Qed.

  (** The destruction of a <<const>> object of class type: the object
      becomes mutable, then it is destroyed as an object of the class. *)
  Example const_destroy_incomplete cls p :
    plan_i (Ffree tu (FreeTemps.delete None (Tqualified QC (Tnamed cls)) p), K) = Aloop.
  Proof. reflexivity. Qed.

  Example const_destroy_complete cls p :
    plan_c (Ffree tu (FreeTemps.delete None (Tqualified QC (Tnamed cls)) p), K) =
    Atau (Fconst (cQp.const 1) (cQp.mut 1) p (Tnamed cls),
          KFthen (Ffree tu (FreeTemps.delete None (Tnamed cls) p)) :: K).
  Proof. reflexivity. Qed.

  (** The change of constness of the parts of an object, one part at a
      time. *)
  Example const_each_complete from to q ty parts :
    plan_c (Fconst_each from to ((q, ty) :: parts), K) =
    Atau (Fconst from to q ty, KFthen (Fconst_each from to parts) :: K).
  Proof. reflexivity. Qed.

  (** <<return x;>> where the copy of [x] can be elided: the machine does
      not elide it. *)
  Example nrvo_incomplete x e : plan_i (Fexec tu ρ (Sreturn_nrvo x e), K) = Aloop.
  Proof. reflexivity. Qed.

  Example nrvo_complete x e :
    plan_c (Fexec tu ρ (Sreturn_nrvo x e), K) = Atau (Fexec tu ρ (Sreturn (Some e)), K).
  Proof. reflexivity. Qed.

  (** A builtin function: the read of the argument objects, the value, a
      new result object. No value is undefined behavior. *)
  Definition expect : Func :=
    Build_Func Tlong [("a"%pstring, Tlong); ("b"%pstring, Tlong)] CC_C Ar_Definite
      exception_spec.MayThrow nil (Some (Builtin "__builtin_expect"%pstring)).

  Example builtin_incomplete p1 p2 :
    enter_code (CF:=incomplete_machine) σ (Ofunction expect) [p1; p2] K = (Floop, K).
  Proof. reflexivity. Qed.

  Example builtin_complete p1 p2 :
    enter_code (CF:=complete_machine) σ (Ofunction expect) [p1; p2] K =
    (Fbuiltin BOfirst Tlong [(Tlong, p1); (Tlong, p2)] nil, K).
  Proof. reflexivity. Qed.

  Example builtin_value v1 v2 c' m :
    run_c (plan_c (Fbuiltin BOfirst Tlong nil [v2; v1], K)) (Fbuiltin BOfirst Tlong nil [v2; v1], K) m c' m <->
    c' = (Fbuiltin_res Tlong v1, K).
  Proof.
    split.
    - by move=> [[v [-> ->]] _].
    - move=> ->. split; last done. by exists v1.
  Qed.

  Example ctz_zero_is_undefined v : ~ m_builtin σ (BOctz int_rank.Iint) [Vint 0] v.
  Proof. by move=> [? _]. Qed.

  Example unreachable_is_undefined v : ~ m_builtin σ BOunreachable nil v.
  Proof. exact id. Qed.

  (** ** An AST that is not well typed *)

  (** An integer literal at a pointer type: the static check fails. *)
  Example ill_typed_incomplete :
    plan_i (Feval VCo tu ρ (Eint 5 (Tptr Tint)), K) = Aloop.
  Proof. reflexivity. Qed.

  Example ill_typed_complete :
    plan_c (Feval VCo tu ρ (Eint 5 (Tptr Tint)), K) = Aunsupported.
  Proof. reflexivity. Qed.

  (** An integer literal: the value must have the type. The incomplete
      machine assumes it ([Aassume]: a loop if it does not hold). The
      complete machine stops ([Funsupported]) if it does not hold. *)
  Example literal_incomplete :
    plan_i (Feval VCo tu ρ (Eint 5 Tint), K) =
    Aassume (has_type_prop (Vint 5) Tint) (Fret (Rval (Vint 5) 1), K).
  Proof. reflexivity. Qed.

  Example literal_complete :
    plan_c (Feval VCo tu ρ (Eint 5 Tint), K) =
    Acheck (has_type_prop (Vint 5) Tint) (Fret (Rval (Vint 5) 1), K).
  Proof. reflexivity. Qed.

  Example check_stop_complete (φ : Prop) c c1 m :
    ~ φ -> run_c (Acheck φ c1) c m (Funsupported, c1.2) m.
  Proof. by right. Qed.

  Example assume_loop_incomplete (φ : Prop) c c1 m :
    ~ φ -> run_i (Aassume φ c1) c m c m.
  Proof. by right. Qed.

  (** ** New-expressions and delete-expressions

      The complete machine has steps for the functions of the C++ runtime
      that allocate and deallocate storage, and for the delete-expression of
      one object. *)

  Example alloc_storage_loop n k c m : run_c (Aalloc_storage AKnew n k) c m c m.
  Proof. by right. Qed.

  (** A null pointer: nothing, or the call of the deallocation function. *)
  Example delete_null_complete global fn ty free c :
    null_dealloc σ global fn ty (Rval Vundef free) K = Some c ->
    plan_c (Fret (Rval (Vptr nullptr) free), KFdelete tu global fn ty :: K) =
    Achoice (Fret (Rval Vundef free), K) c.
  Proof. intros H. by rewrite /plan /= bool_decide_true // H. Qed.

  Example delete_null_virtual global fn cls st free :
    (genv_tu σ).(types) !! cls = Some (Gstruct st) -> has_virtual_dtor st = true ->
    plan_c (Fret (Rval (Vptr nullptr) free), KFdelete tu global fn (Tnamed cls) :: K) =
    Atau (Fret (Rval Vundef free), K).
  Proof. intros H1 H2. by rewrite /plan /= bool_decide_true // /null_dealloc /= H1 H2. Qed.

  Example delete_incomplete fn e ty :
    plan_i (Feval VCo tu ρ (Edelete false false fn e ty), K) = Aloop.
  Proof. reflexivity. Qed.

  (** The deletion of an object: the pointer for the deallocation function is
      the storage [ps] of the new-expression, not the object [p]. *)
  Example delete_storage op ty ety sz p r :
    exists k, plan_c (Fdelete op ty ety sz 0 p r, K) = Aend_new ENdelete ty p k /\
      forall ps, k ps = (Ffree (genv_tu σ) (FreeTemps.delete None ty p),
                       KFthen (Fdealloc op ety sz ps r) :: K).
  Proof. eexists. split; first reflexivity. done. Qed.

  (** The deallocation function: a call, also for a function of the C++
      runtime ([mem_code] gives its code). *)
  Example dealloc_call fn f ty al sz p r :
    (genv_tu σ).(symbols) !! fn = Some (Ofunction f) ->
    align_of (σ:=σ) ty = Some al ->
    plan_c (Fdealloc (fn, delete_operator.default) ty sz p r, K) =
    Atau (Fdiscard (genv_tu σ) (Rbind (localname.opaque 0) p (Remp None None Tvoid))
            (Ecall (Ecast Cfun2ptr (Eglobal fn (type_of_value (Ofunction f))))
               [Ecast (Cbitcast (Tptr Tvoid)) (Eaddrof (Eopaque_ref 0 (Tref Tuchar)))]),
          KFdealloc (genv_tu σ) r :: K).
  Proof. move=> Hf Ha. by rewrite /plan /= /plan_dealloc /= Hf Ha. Qed.

  (** The default sized deallocation function calls the function without the
      size that the program defines ([new.delete.single]). *)
  Example dealloc_forward f body p sz :
    (genv_tu σ).(symbols) !! "operator delete(void* )"%cpp_name = Some (Ofunction f) ->
    f.(f_body) = Some (Impl body) ->
    replaced_new σ false false = false ->
    runtime_forward (CF:=complete_machine) σ (BOdealloc AKnew true) [Tptr Tvoid; Tulong] [p; sz] =
    Some (Fforward AKnew p sz
            (Fcall (type_of_value (Ofunction f)) (_global "operator delete(void* )"%cpp_name) [p])).
  Proof. move=> Hf Hb Hn. by rewrite /runtime_forward /= Hn /replaced_call Hf Hb. Qed.

  (** The nothrow function for aligned storage: the alignment stays, not the
      tag ([new.delete.single]). *)
  Example dealloc_forward_aligned f body p al tag nt :
    (genv_tu σ).(symbols) !! "operator delete(void*, enum std::align_val_t)"%cpp_name =
      Some (Ofunction f) ->
    f.(f_body) = Some (Impl body) ->
    runtime_forward (CF:=complete_machine) σ (BOdealloc AKnew false)
      [Tptr Tvoid; Talign_val_t; Tref (Tnamed nt)] [p; al; tag] =
    Some (Fcall (type_of_value (Ofunction f))
            (_global "operator delete(void*, enum std::align_val_t)"%cpp_name) [p; al]).
  Proof. move=> Hf Hb. by rewrite /runtime_forward /= /replaced_call Hf Hb. Qed.

  (** The program replaces the allocation function for arrays: the storage
      can be that of <<operator new>>. *)
  Example dealloc_replaced_new ts :
    replaced_new σ true (bool_decide (Talign_val_t ∈ ts)) = true ->
    runtime_op σ (BOdealloc AKnew_array true) ts = BOdealloc AKnew false.
  Proof. move=> H. by rewrite /runtime_op H. Qed.

  (** An array in storage that a placement <<new>> did not allocate: no
      delete-expression can delete it. *)
  Example placement_array arr e free0 free ps :
    ps <> nullptr ->
    exists k, plan_c (Fret (Rval (Vptr ps) free), KFnew_arr tu ρ arr 0 false (Some e) free0 :: K) =
      Anew arr ps k /\
      forall pobj, (k pobj).1 = Fend_new ENplaced arr pobj (Finitialize tu ρ arr pobj e).
  Proof. move=> ?. rewrite /plan /= bool_decide_false //. eexists. split; first reflexivity. done. Qed.

  Example dealloc_incomplete op ty sz p r :
    plan_i (Fdealloc op ty sz p r, K) = Aloop.
  Proof. reflexivity. Qed.

  Example end_new_complete md ty p f :
    plan_c (Fend_new md ty p f, K) = Aend_new md ty p (fun _ => (f, K)).
  Proof. reflexivity. Qed.

  (** A new-expression for an array: the bound first ([KFnew_bound]). A
      negative bound throws an exception in C++, which the machine does not
      model. *)

  Example new_array_complete fn es pa aty bound oinit cleanup :
    plan_c (Feval VCo tu ρ (Enew fn es (new_form.Allocating pa) aty (Some bound) oinit cleanup), K) =
    Atau (Feval VCo tu ρ bound,
          KFnew_bound tu ρ fn es true pa aty oinit ::
            KFnew_guard tu cleanup (length es) None :: K).
  Proof. reflexivity. Qed.

  Example new_array_incomplete fn es pa aty bound oinit cleanup :
    plan_i (Feval VCo tu ρ (Enew fn es (new_form.Allocating pa) aty (Some bound) oinit cleanup), K) =
    Aloop.
  Proof. reflexivity. Qed.

  Example new_array_negative_bound fn es alloc pa aty oinit free :
    plan_c (Fret (Rval (Vint (-1)) free), KFnew_bound tu ρ fn es alloc pa aty oinit :: K) =
    Aunsupported.
  Proof. reflexivity. Qed.

  Example delete_array_null_complete global fn ety free :
    plan_c (Fret (Rval (Vptr nullptr) free), KFdelete_arr tu global fn ety :: K) =
    Atau (Fret (Rval Vundef free), K).
  Proof. by rewrite /plan /= bool_decide_true. Qed.

  (** ** Unions

      The complete machine has steps on the memory for the start, the end
      and the copy of an object of a union. The destructor of a union ends
      the object and does not destroy the active member. *)

  Example initlist_union_incomplete ty p fld oe t :
    plan_i (Finit tu ρ ty p (Einitlist_union fld oe t), K) = Aloop.
  Proof. reflexivity. Qed.

  Example open_union_complete cls oi p f :
    plan_c (Fopen_union cls oi p f, K) = Aopen_union cls oi p (f, K).
  Proof. reflexivity. Qed.

  Example dtor_union_complete cls p :
    plan_c (Fret (Rstmt Normal), KFdtor_union cls p :: K) =
    Aclose_union cls p (Fret Rdone, KFcallee Tvoid Normal :: K).
  Proof. reflexivity. Qed.

  Example union_copy_complete cls src dst :
    plan_c (Fucopy cls src dst false, K) =
    Acopy_union cls src dst (Fret Rdone, KFcallee Tvoid Normal :: K).
  Proof. reflexivity. Qed.

  (** ** Structured bindings and static local variables *)

  Example decompose_incomplete init x ds :
    plan_i (Fdecl tu ρ (Ddecompose init x ds), K) = Aloop.
  Proof. reflexivity. Qed.

  Example decompose_complete init x ds :
    plan_c (Fdecl tu ρ (Ddecompose init x ds), K) =
    Atau (Fdecl tu ρ (Dvar x (decltype_of_expr init) (Some init)), KFbindings tu ρ ds :: K).
  Proof. reflexivity. Qed.

  (** An initialized variable is not initialized again. A declaration that
      the control enters again during the initialization is undefined
      behavior: no configuration. *)

  Example static_done nm ty init :
    static_next (CF:=complete_machine) σ tu ρ nm ty init SSdone K =
    Some (Fret (Renv ρ FreeTemps.id), K).
  Proof. reflexivity. Qed.

  Example static_running nm ty init :
    static_next (CF:=complete_machine) σ tu ρ nm ty init SSrunning K = None.
  Proof. reflexivity. Qed.

  Example static_incomplete ts nm ty init :
    plan_i (Fdecl tu ρ (Dinit ts nm ty init), K) = Aloop.
  Proof. reflexivity. Qed.

  (** ** The functions of the C library on the bytes of objects

      A call is a step on the memory ([Amem_fn]). *)

  Example memcpy_decode : builtin_decode "__builtin_memcpy"%pstring = Some (BOmem MFmemcpy).
  Proof. reflexivity. Qed.

  Example memcpy_complete rty args :
    plan_c (Fbuiltin (BOmem MFmemcpy) rty nil args, K) =
    Amem_fn MFmemcpy (rev args) (fun v => (Fbuiltin_res rty v, K)).
  Proof. reflexivity. Qed.

  (** ** Classes with virtual bases

      The complete machine constructs a complete object in steps: the
      locations of the virtual bases ([Avbases]), their initializers, then
      the constructor on the non-virtual part. A conversion to a virtual
      base reads the location from the memory. *)

  Example vbase_cast_incomplete ty e :
    plan_i (Feval VCl tu ρ (Ecast (Cderived2vbase (Tref ty)) e), K) = Aloop.
  Proof. reflexivity. Qed.

  Example vbase_cast_null_complete derived vb ty free :
    plan_c (Fret (Rval (Vptr nullptr) free), KFvbcast derived vb ty true :: K) =
    Atau (Fret (Rval (Vptr nullptr) free), K).
  Proof. by rewrite /plan /= bool_decide_true. Qed.

  Example vb_inits_done_complete : plan_c (Fvb_inits tu ρ nil, K) = Atau (Fret Rdone, K).
  Proof. reflexivity. Qed.

  Example vb_ident_complete enter cls p f :
    plan_c (Fvb_ident enter cls p f, K) = Avb_ident enter cls p (f, K).
  Proof. reflexivity. Qed.

  Example vb_enter_complete cls p free :
    plan_c (Fret (Rtemps free), KFvb_enter cls p :: K) =
    Avb_ident true cls p (Fret (Rtemps free), K).
  Proof. reflexivity. Qed.

  Example vimpl_here_complete tq fty this args c cpath fn :
    plan_c (Fvimpl tq fty this args (dispatch.VHere c cpath fn), K) =
    Atau (Fcall (Tmember_func (tqualified tq (Tnamed c)) fty) (_global fn)
            (this ,, base_to_derived c cpath :: args), K).
  Proof. reflexivity. Qed.

  (** ** The copy of an array, and the address of a pointer as an integer *)

  Example arrayloop_end_complete ety trg init idxp free :
    plan_c (Farrloop tu ρ ety trg init idxp nil free, K) =
    Afree (abi.size_t_type tu.(abi)) idxp (Fret (Rtemps free), K).
  Proof. reflexivity. Qed.

  Example arrayloop_incomplete ty p oname src level n init aty :
    plan_i (Finit tu ρ ty p (Earrayloop_init oname src level n init aty), K) = Aloop.
  Proof. reflexivity. Qed.

  (** A member of reference type: the initializer gives the location that the
      reference refers to. The incomplete machine loops. *)
  Example init_ref_member_complete p x :
    plan_c (Finitialize tu ρ (Tref Tint) p (Evar x Tint), K) =
    Atau (Feval VCl tu ρ (Evar x Tint), KFinit_ref Tint p :: K).
  Proof. reflexivity. Qed.

  Example init_ref_member_incomplete p e :
    plan_i (Finitialize tu ρ (Tref Tint) p e, K) = Aloop.
  Proof. reflexivity. Qed.

  (** <<va_arg>>. *)
  Example va_arg_complete e ty :
    let e := Ecast Carray2ptr e in
    plan_c (Feval VCo tu ρ (Eva_arg e ty), K) = Atau (Feval VCo tu ρ e, KFva_arg false ty :: K).
  Proof. reflexivity. Qed.

  (** The operand is a parameter of type <<va_list>>, thus a pointer. *)
  Example va_arg_param x t ty :
    let e := Ecast Cl2r (Evar x (Tptr t)) in
    plan_c (Feval VCo tu ρ (Eva_arg e ty), K) = Atau (Feval VCo tu ρ e, KFva_arg true ty :: K).
  Proof. reflexivity. Qed.

  (** A reference to such a parameter: the footnote of C17 7.16/3. *)
  Example va_arg_reference x t ty :
    let e := Ecast Cl2r (Evar x (Tref (Tptr t))) in
    plan_c (Feval VCo tu ρ (Eva_arg e ty), K) = Atau (Feval VCo tu ρ e, KFva_arg false ty :: K).
  Proof. reflexivity. Qed.

  (** A statement expression is not a function. *)
  Example call_depth_stmt_expr t vc c f1 f2 :
    call_depth (KFcall t c :: KFcall_ret tu vc t f1 f2 :: KFstmt_expr :: K) = call_depth K.
  Proof. reflexivity. Qed.

  (** The type of the last parameter for <<va_start>> before C++26. *)
  Example va_promoted_ref x : va_promoted (Evar x (Tref Tint)) = Some true.
  Proof. reflexivity. Qed.
  Example va_promoted_int x : va_promoted (Evar x Tint) = Some false.
  Proof. reflexivity. Qed.
  Example va_promoted_enum x n : va_promoted (Evar x (Tenum n)) = None.
  Proof. reflexivity. Qed.

  (** A destructor is a running function. *)
  Example call_depth_dtor cls p : call_depth [KFdtor cls p; KFcall Tint nil] = 2.
  Proof. reflexivity. Qed.

  Example va_arg_incomplete e ty : plan_i (Feval VCo tu ρ (Eva_arg e ty), K) = Aloop.
  Proof. reflexivity. Qed.

  (** The machine does not model an object of class or array type with a lower
      alignment than its type. *)
  Example init_realigned_complete ty p n t e :
    plan_c (Finit tu ρ ty p (Ecast (Cnoop (Trealigned n t)) e), K) = Aunsupported.
  Proof. reflexivity. Qed.

  Example ptr2int_complete e ty1 :
    type_of e = Tptr ty1 ->
    plan_c (Feval VCo tu ρ (Ecast (Cptr2int Tulong) e), K) =
    Atau (Feval VCo tu ρ e, KFptr2int int_rank.Ilong Unsigned :: K).
  Proof. move=> He. by rewrite /plan /= He. Qed.

  (** ** Pointers to members

      Only the complete machine has steps for them. *)

  Section member_pointers.
    Variables (cls : globname) (m : atomic_name) (ty : type).

    (** [&cls::x], for a data member [x] of [cls]. *)
    Example member_pointer_complete c x z :
      let cls := Nglobal (Nid c) in
      offset_of σ cls (Nid x) = Some z ->
      plan_c (Feval VCo tu ρ (Eglobal_member (Nscoped cls (Nid x)) ty), K) =
      Atau (Fret (Rval (Vmember_ptr cls (Some (Nid x))) FreeTemps.id), K).
    Proof. move=> d H. by rewrite /plan /= /Adiff /= H. Qed.

    (** [&cls::f], for a member function [f]. *)
    Example member_function_pointer_complete c f :
      let cls := Nglobal (Nid c) in
      let m := Nfunction function_qualifiers.N f nil in
      plan_c (Feval VCo tu ρ (Eglobal_member (Nscoped cls m) ty), K) =
      Atau (Fret (Rval (Vmember_ptr cls (Some m)) FreeTemps.id), K).
    Proof. reflexivity. Qed.

    Example member_pointer_incomplete nm :
      plan_i (Feval VCo tu ρ (Eglobal_member nm ty), K) = Aloop.
    Proof. reflexivity. Qed.

    (** A specialization of a member function template: [Vmember_ptr] has no
        template arguments. *)
    Example member_template_complete nm args :
      plan_c (Feval VCo tu ρ (Eglobal_member (Ninst nm args) ty), K) = Aunsupported.
    Proof. reflexivity. Qed.

    (** The null value has the class in its type. *)
    Example mptr_null_class : mptr_null (Tmember_pointer (Tnamed cls) ty) = Some (Vmember_ptr cls None).
    Proof. reflexivity. Qed.

    (** The operands of <<.*>> and <<->*>> have two orders, also since C++17,
        because of GCC (SkyLabsAI/BRiCk#894). *)
    Example mptr_order arrow e pm o :
      plan_mptr tu ρ arrow e pm o K =
      let f1 := Farg tu ρ (CIobj arrow e) in
      let f2 := Feval VCo tu ρ pm in
      Achoice (f1, KF2fst true f2 o :: K) (f2, KF2fst false f1 o :: K).
    Proof. reflexivity. Qed.

    (** A null pointer to member: undefined behavior. *)
    Example mptr_field_null p f1 f2 free :
      plan_c (Fapply2 (Omptr_field cls ty) (Rloc p f1) (Rval (Vmember_ptr cls None) f2) free, K) =
      Astuck.
    Proof. rewrite /plan /= /Adiff /=. by rewrite bool_decide_true. Qed.

    Example mptr_field_step p f1 f2 free :
      plan_c (Fapply2 (Omptr_field cls ty) (Rloc p f1) (Rval (Vmember_ptr cls (Some m)) f2) free, K) =
      Atau (Fret (Rloc p free), KFmember cls m ty :: K).
    Proof. rewrite /plan /= /Adiff /=. by rewrite bool_decide_true. Qed.

    Example mptr_field_incomplete r1 r2 free :
      plan_i (Fapply2 (Omptr_field cls ty) r1 r2 free, K) = Aloop.
    Proof. reflexivity. Qed.

    (** Comparison ([expr.eq]/5). *)
    Example mptr_eq_null : mptr_eq σ cls None None = MCis true.
    Proof. reflexivity. Qed.
    Example mptr_eq_not_null : mptr_eq σ cls (Some m) None = MCis false.
    Proof. reflexivity. Qed.
    (** Two data members of a union. *)
    Example mptr_eq_union u x y :
      glob_def σ cls = Some (Gunion u) ->
      mptr_eq σ cls (Some (Nid x)) (Some (Nid y)) = MCis true.
    Proof. move=> H. by rewrite /mptr_eq /= H orb_true_r. Qed.
    (** A comparison with a pointer to a virtual member function is
        unspecified. *)
    Example mptr_eq_virtual q f ts m2 q2 :
      mptr_virtual σ cls (Nfunction q f ts) = true ->
      fn_quals m2 = Some q2 ->
      exists b, mptr_eq σ cls (Some (Nfunction q f ts)) (Some m2) = MCany b.
    Proof. move=> Hv Hm. rewrite /mptr_eq Hm Hv /=. by eexists. Qed.

    (** The call through a pointer to a virtual member function is a virtual
        call. *)
    Example mptr_fin_virtual q f ts vc fty rty pts :
      let m := Nfunction q f ts in
      mptr_virtual σ cls m = true ->
      mptr_fin σ cls m (CallPFin vc fty rty pts) =
      Some (CallVFin vc (function_qualifiers.to_type_qualifiers q) cls (Nscoped cls m) fty rty pts).
    Proof. move=> /= ->. reflexivity. Qed.
  End member_pointers.

  (** An object whose name cpp2v does not support: another object can have the
      same name. *)
  Example unsupported_name_complete msg ty :
    plan_c (Feval VCl tu ρ (Eglobal (Nscoped (Nglobal (Nid "C")) (Nunsupported_atomic msg)) ty), K) =
    Aunsupported.
  Proof. reflexivity. Qed.

  (** ** Resource exhaustion: the same loop in the two variants *)

  Example alloc_loop_incomplete ty k c m : run_i (Aalloc ty k) c m c m.
  Proof. by right. Qed.

  Example alloc_loop_complete ty k c m : run_c (Aalloc ty k) c m c m.
  Proof. by right. Qed.

  (** ** Code without a body *)

  Definition no_body : Func :=
    Build_Func Tvoid nil CC_C Ar_Definite exception_spec.MayThrow nil None.

  Example no_body_incomplete args :
    enter_code (CF:=incomplete_machine) σ (Ofunction no_body) args K = (Floop, K).
  Proof. reflexivity. Qed.

  Example no_body_complete args :
    enter_code (CF:=complete_machine) σ (Ofunction no_body) args K =
    (Funsupported, K).
  Proof. reflexivity. Qed.

  (** ** A step that the memory decides

      The incomplete machine can always loop. The complete machine has only
      the step of the memory. *)

  Example typeinfo_incomplete ty t free :
    plan_i (Ftypeinfo ty t free, K) =
    Amem (fun m c' =>
      (exists p, mem_type_info σ m ty t p /\ c' = (Fret (Rloc p free), K)) \/
      c' = (Floop, K)).
  Proof. reflexivity. Qed.

  Example typeinfo_complete ty t free :
    plan_c (Ftypeinfo ty t free, K) =
    Amem (fun m c' => exists p, mem_type_info σ m ty t p /\ c' = (Fret (Rloc p free), K)).
  Proof. reflexivity. Qed.

  Example claim_obj_incomplete ty p c1 c m : run_i (Aclaim_obj ty p c1) c m c m.
  Proof. by right. Qed.

  Example claim_obj_complete ty p c1 c m c' m' :
    run_c (Aclaim_obj ty p c1) c m c' m' <-> mem_claim_obj σ m ty p m' /\ c' = c1.
  Proof. reflexivity. Qed.

  Example new_incomplete ty ps k c m : run_i (Anew ty ps k) c m c m.
  Proof. by right. Qed.

  Example new_complete ty ps k c m c' m' :
    run_c (Anew ty ps k) c m c' m' <->
    exists pobj, mem_new_obj σ m ty ps pobj m' /\ c' = k pobj.
  Proof. reflexivity. Qed.

  (** ** The GNU operator <<common ?: el>> as an initializer

      The two variants have the same steps. A glvalue common operand is the
      object itself. A prvalue common operand of value type goes into a
      temporary. The conditional initializes the object of type [ity] at
      [addr], which is not the location [p] of the common operand. These examples
      check only the next step of each configuration, not a complete run. *)

  Example gnu_conditional_glvalue n x tst th el ity ty addr :
    let c := (Finit tu ρ ity addr (Eif2 n (Evar x Tint) tst th el ty), K) in
    let a := Atau (Feval VCl tu ρ (Evar x Tint), KFinit_cond2 tu ρ n ity addr tst th el :: K) in
    plan_i c = a /\ plan_c c = a.
  Proof. split; reflexivity. Qed.

  Example gnu_conditional_prvalue n z tst th el ity ty addr :
    let c := (Finit tu ρ ity addr (Eif2 n (Eint z Tint) tst th el ty), K) in
    let a := Atau (Feval VCx tu ρ (Ematerialize_temp (Eint z Tint) Xvalue),
                   KFinit_cond2 tu ρ n ity addr tst th el :: K) in
    plan_i c = a /\ plan_c c = a.
  Proof. split; reflexivity. Qed.

  Example gnu_conditional_test n ity addr tst th el p free1 :
    let c := (Fret (Rloc p free1), KFinit_cond2 tu ρ n ity addr tst th el :: K) in
    let ρ' := Rbind (localname.opaque n) p ρ in
    let a := Atau (Feval VCo tu ρ' tst,
                   KFinit_cond2_br (type_of tst) tu ρ' ity addr th el free1 :: K) in
    plan_i c = a /\ plan_c c = a.
  Proof. split; reflexivity. Qed.

  (** The branch initializes the object at [addr]. The step then adds the
      temporaries of the test before those of the common operand. *)
  Example gnu_conditional_branch ity addr th el w free1 free2 :
    let c := (Fret (Rval w free2), KFinit_cond2_br Tbool tu ρ ity addr th el free1 :: K) in
    let a := truth σ Tbool w (fun b =>
      (Finit tu ρ ity addr (if b then th else el),
       KFinit_addfree (free2 >*> free1)%free :: K)) in
    plan_i c = a /\ plan_c c = a.
  Proof. split; reflexivity. Qed.

  (** Only the complete machine accepts a throw-expression as the last operand. *)
  Example gnu_conditional_throw n z :
    let common := Eint z Tint in
    let tst := Ecast Cint2bool (Eopaque_ref n Tint) in
    let th := Eopaque_ref n Tint in
    let el := Ethrow Tint None (Eint 1 Tint) in
    let c := (Feval VCo tu ρ (Eif2 n common tst th el Tint), K) in
    plan_i c = Aloop /\
    plan_c c = Atau (Feval VCx tu ρ (Ematerialize_temp common Xvalue),
                     KFcond2 VCo tu ρ n tst th el :: K).
  Proof. split; reflexivity. Qed.

  (** An exception in the test destroys the temporaries of the common operand.
      An exception in the common operand finds no object in the frame. The
      machine unwinds only if there is a handler. *)
  Example gnu_conditional_unwind n ity addr tst th el p free1 s :
    let K := KFtry tu ρ false [Hcatch_all s] :: K in
    let u free := (Funwind tu Tint p false free : focus) in
    plan_c (u FreeTemps.id, KFinit_cond2 tu ρ n ity addr tst th el :: K) =
      Atau (u FreeTemps.id, K) /\
    plan_c (u FreeTemps.id, KFinit_cond2_br Tbool tu ρ ity addr th el free1 :: K) =
      Atau (u free1, K).
  Proof. split; reflexivity. Qed.

  (** ** Const arrays and const members

      [Tqualified QC (Tarray Tint 2)] is the type of a <<constexpr>> array. The complete
      machine treats it as [Tarray (Tqualified QC Tint) 2]. *)
  Example const_array_type :
    arr_norm (CF:=complete_machine) (Tqualified QC (Tarray Tint 2)) = Tarray (Tqualified QC Tint) 2 /\
    arr_norm (CF:=complete_machine) (Tqualified QC (Tarray (Tarray Tint 3) 2)) =
      Tarray (Tarray (Tqualified QC Tint) 3) 2 /\
    arr_norm (CF:=complete_machine) (Tarray (Tqualified QC Tint) 2) = Tarray (Tqualified QC Tint) 2 /\
    arr_norm (CF:=incomplete_machine) (Tqualified QC (Tarray Tint 2)) = Tqualified QC (Tarray Tint 2).
  Proof. repeat split; reflexivity. Qed.

  (** A <<const>> member of class type is a class member: its destructor runs. *)
  Example const_class_member c o :
    fld_ok_c (Tqualified QC (Tnamed c)) = true /\
    fld_ok_c (Tqualified QC (Tarray (Tnamed c) 2)) = true /\
    fld_ok_c (Tqualified QV (Tnamed c)) = false /\
    dtor_subs σ o (Tqualified QC (Tnamed c)) = DImut o c :: dtor_subs σ o (Tnamed c).
  Proof. repeat split; reflexivity. Qed.

  (** ** A state that the machine does not expect

      The numbers of parameters and of arguments differ. *)

  Example arity_incomplete p ρ' body ret :
    plan_i (Fbind nil (p :: nil) ρ' nil body ret, K) = Aloop.
  Proof. reflexivity. Qed.

  Example arity_complete p ρ' body ret :
    plan_c (Fbind nil (p :: nil) ρ' nil body ret, K) = Aunsupported.
  Proof. reflexivity. Qed.
End variants.
