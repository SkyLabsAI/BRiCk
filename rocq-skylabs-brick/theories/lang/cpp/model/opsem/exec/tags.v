(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * Names of the constructors of the AST and of the configurations

Claude (an AI model of Anthropic) wrote this file.

The runner ([run.v]) uses these names to say where the machine stops. Each
function gives the name of the head constructor of its argument. The script
[tests/opsem_runner/gen_tags.py] writes this file: the names are in the order
of the constructors. The proof fails if their number changes, but not if two
constructors change places. *)

Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.model.opsem.machine.

#[local] Open Scope pstring_scope.

Definition expr_tag (x : Expr) : PrimString.string.
Proof.
  destruct x;
    [> exact "Eparam" |
     exact "Eunresolved_global" |
     exact "Eunresolved_sizeof_pack" |
     exact "Eunresolved_unop" |
     exact "Eunresolved_binop" |
     exact "Eunresolved_call" |
     exact "Eunresolved_member_call" |
     exact "Eunresolved_parenlist" |
     exact "Eunresolved_initlist" |
     exact "Eunresolved_member" |
     exact "Eunresolved_string_literal" |
     exact "Evar" |
     exact "Eenum_const" |
     exact "Eglobal" |
     exact "Eglobal_member" |
     exact "Echar" |
     exact "Estring" |
     exact "Eint" |
     exact "Ebool" |
     exact "Efloat" |
     exact "Eunop" |
     exact "Ebinop" |
     exact "Ederef" |
     exact "Eaddrof" |
     exact "Eassign" |
     exact "Eassign_op" |
     exact "Epreinc" |
     exact "Epostinc" |
     exact "Epredec" |
     exact "Epostdec" |
     exact "Eseqand" |
     exact "Eseqor" |
     exact "Ecomma" |
     exact "Ecall" |
     exact "Eexplicit_cast" |
     exact "Ecast" |
     exact "Emember" |
     exact "Ebitfield" |
     exact "Ebf_glvalue" |
     exact "Ebf_andclean" |
     exact "Ebf_comma" |
     exact "Ebf_if" |
     exact "Ebf_assign" |
     exact "Ebf_assign_op" |
     exact "Ebf_preinc" |
     exact "Ebf_predec" |
     exact "Ebf_postinc" |
     exact "Ebf_postdec" |
     exact "Emember_ignore" |
     exact "Emember_call" |
     exact "Eoperator_call" |
     exact "Esubscript" |
     exact "Esizeof" |
     exact "Ealignof" |
     exact "Etypeid" |
     exact "Eoffsetof" |
     exact "Econstructor" |
     exact "Einherited_constructor" |
     exact "Elambda" |
     exact "Eimplicit" |
     exact "Eimplicit_init" |
     exact "Eif" |
     exact "Eif2" |
     exact "Ethis" |
     exact "Enull" |
     exact "Einitlist" |
     exact "Einitlist_union" |
     exact "Einitlist_std" |
     exact "Enew" |
     exact "Edelete" |
     exact "Eandclean" |
     exact "Ematerialize_temp" |
     exact "Eextended_temp" |
     exact "Eoverlapping_init" |
     exact "Eatomic" |
     exact "Estmt" |
     exact "Eva_arg" |
     exact "Epseudo_destructor" |
     exact "Earrayloop_init" |
     exact "Earrayloop_index" |
     exact "Eopaque_ref" |
     exact "Ethrow" |
     exact "Erethrow" |
     exact "Eunsupported" ].
Defined.

Definition stmt_tag (x : Stmt) : PrimString.string.
Proof.
  destruct x;
    [> exact "Sseq" |
     exact "Sdecl" |
     exact "Sif" |
     exact "Sif_consteval" |
     exact "Swhile" |
     exact "Sfor" |
     exact "Sdo" |
     exact "Sswitch" |
     exact "Scase" |
     exact "Sdefault" |
     exact "Sbreak" |
     exact "Scontinue" |
     exact "Sreturn" |
     exact "Sreturn_nrvo" |
     exact "Sexpr" |
     exact "Sattr" |
     exact "Sasm" |
     exact "Slabeled" |
     exact "Sgoto" |
     exact "Stry" |
     exact "Sunsupported" ].
Defined.

Definition cast_tag (x : Cast) : PrimString.string.
Proof.
  destruct x;
    [> exact "Cdependent" |
     exact "Cbitcast" |
     exact "Clvaluebitcast" |
     exact "Cl2r" |
     exact "Cl2r_bitcast" |
     exact "Cl2r_bitfield" |
     exact "Cnoop" |
     exact "Carray2ptr" |
     exact "Cfun2ptr" |
     exact "Cint2ptr" |
     exact "Cptr2int" |
     exact "Cptr2bool" |
     exact "Cintegral" |
     exact "Cint2bool" |
     exact "Cfloat2bool" |
     exact "Cfloat2int" |
     exact "Cint2float" |
     exact "Cfloat" |
     exact "Cnull2ptr" |
     exact "Cnull2memberptr" |
     exact "Cbuiltin2fun" |
     exact "C2void" |
     exact "Cctor" |
     exact "Cuser" |
     exact "Cdynamic" |
     exact "Cderived2base" |
     exact "Cbase2derived" |
     exact "Cderived2vbase" |
     exact "Cunsupported" ].
Defined.

Definition type_tag (x : type) : PrimString.string.
Proof.
  destruct x;
    [> exact "Tparam" |
     exact "Tresult_param" |
     exact "Tresult_global" |
     exact "Tresult_unop" |
     exact "Tresult_binop" |
     exact "Tresult_call" |
     exact "Tresult_member_call" |
     exact "Tresult_parenlist" |
     exact "Tresult_member" |
     exact "Tauto" |
     exact "Tptr" |
     exact "Tref" |
     exact "Trv_ref" |
     exact "Tnum" |
     exact "Tchar_" |
     exact "Tvoid" |
     exact "Tarray" |
     exact "Tincomplete_array" |
     exact "Tvariable_array" |
     exact "Tnamed" |
     exact "Tenum" |
     exact "Tfunction" |
     exact "Tbool" |
     exact "Tmember_pointer" |
     exact "Tfloat_" |
     exact "Tqualified" |
     exact "Trealigned" |
     exact "Tnullptr" |
     exact "Tarch" |
     exact "Tdecltype" |
     exact "Texprtype" |
     exact "Tattributed" |
     exact "Tunsupported" ].
Defined.

Definition vardecl_tag (x : VarDecl) : PrimString.string.
Proof.
  destruct x;
    [> exact "Dvar" |
     exact "Ddecompose" |
     exact "Dinit" |
     exact "Dvla_bounds" ].
Defined.

Definition focus_tag (x : focus) : PrimString.string.
Proof.
  destruct x;
    [> exact "Feval" |
     exact "Fdiscard" |
     exact "Finitialize" |
     exact "Finit" |
     exact "Finitlist" |
     exact "Ffill" |
     exact "Fclaim" |
     exact "Fexec" |
     exact "Fblock" |
     exact "Fdecls" |
     exact "Fdecl" |
     exact "Ffree" |
     exact "Fapply2" |
     exact "Fcall" |
     exact "Fvcall" |
     exact "Fconst" |
     exact "Fbind" |
     exact "Fmutables" |
     exact "Fbuiltin" |
     exact "Fstores" |
     exact "Fbuiltin_res" |
     exact "Fconst_each" |
     exact "Farg" |
     exact "Fargs" |
     exact "Finitref" |
     exact "Fopen" |
     exact "Fcbind" |
     exact "Finits" |
     exact "Feach" |
     exact "Fdmembers" |
     exact "Ficall" |
     exact "Fret" |
     exact "Fatom_args" |
     exact "Fatom" |
     exact "Fbf" |
     exact "Ftypeinfo" |
     exact "Ffree_storage" |
     exact "Fdealloc" |
     exact "Fopen_union" |
     exact "Fucopy_ref" |
     exact "Fucopy" |
     exact "Fbindings" |
     exact "Fstatic_set" |
     exact "Fvctor" |
     exact "Fvbind" |
     exact "Fvb_inits" |
     exact "Fbase_ctor" |
     exact "Fvb_ident" |
     exact "Fident" |
     exact "Fvdestroy" |
     exact "Fvb_dtors" |
     exact "Ffree_obj" |
     exact "Farrloop" |
     exact "Fvimpl" |
     exact "Fend_new" |
     exact "Fforward" |
     exact "Fdelete" |
     exact "Funwind" |
     exact "Fparts" |
     exact "Fterminate" |
     exact "Floop" |
     exact "Funsupported" |
     exact "Fstuck" ].
Defined.

Definition frame_tag (x : frame) : PrimString.string.
Proof.
  destruct x;
    [> exact "KFthrow" |
     exact "KFunwind" |
     exact "KFtry" |
     exact "KFcatch" |
     exact "KFhandler" |
     exact "KFnoexcept" |
     exact "KFctor" |
     exact "KFparts" |
     exact "KFpart" |
     exact "KFnew_guard" |
     exact "KFno_unwind" |
     exact "KFl2r" |
     exact "KFbf_field" |
     exact "KFbf_glvalue" |
     exact "KFbf_comma" |
     exact "KFbf_cond" |
     exact "KFbf_l2r" |
     exact "KFbf_store" |
     exact "KFunop" |
     exact "KF2fst" |
     exact "KF2snd" |
     exact "KFseqand" |
     exact "KFseqor" |
     exact "KFtobool" |
     exact "KFcomma" |
     exact "KFaddfree" |
     exact "KFdiscard" |
     exact "KFbf_discard" |
     exact "KFaddrof" |
     exact "KFderef" |
     exact "KFcond" |
     exact "KFcond2" |
     exact "KFcond2_br" |
     exact "KFclean" |
     exact "KFinit_clean" |
     exact "KFint2bool" |
     exact "KFptr2bool" |
     exact "KFintegral" |
     exact "KFfloat" |
     exact "KFany_nan" |
     exact "KFconst" |
     exact "KFoffset" |
     exact "KFoffset_loc" |
     exact "KFdyncast" |
     exact "KFdyncast_loc" |
     exact "KFtypeid" |
     exact "KFinit_store" |
     exact "KFinit_ref" |
     exact "KFtemp" |
     exact "KFext" |
     exact "KFdecl_ext" |
     exact "KFcast_ref" |
     exact "KFinitlist" |
     exact "KFincdec" |
     exact "KFarith" |
     exact "KFstore" |
     exact "KFincdec_ptr" |
     exact "KFbinop1" |
     exact "KFmember" |
     exact "KFignore" |
     exact "KFinit_comma" |
     exact "KFinit_cond" |
     exact "KFinit_cond2" |
     exact "KFinit_cond2_br" |
     exact "KFinit_addfree" |
     exact "KFatom_arg" |
     exact "KFret" |
     exact "KFthen" |
     exact "KFexpr" |
     exact "KFif" |
     exact "KFseq" |
     exact "KFdecls" |
     exact "KFdecl" |
     exact "KFdecl_block" |
     exact "KFscope" |
     exact "KFloop" |
     exact "KFreturn" |
     exact "KFdo" |
     exact "KFfor" |
     exact "KFfor_decl" |
     exact "KFswitch" |
     exact "KFswitch_sel" |
     exact "KFswitch_body" |
     exact "KFva_start" |
     exact "KFva_arg" |
     exact "KFstmt_expr" |
     exact "KFcall" |
     exact "KFcallee" |
     exact "KFbind" |
     exact "KFmutables" |
     exact "KFagg_ident" |
     exact "KFthen_ret" |
     exact "KFinit_const" |
     exact "KFfunptr" |
     exact "KFargobj" |
     exact "KFargcls" |
     exact "KFargs" |
     exact "KFcall_ret" |
     exact "KFinit_ret" |
     exact "KFrecv" |
     exact "KFfree_ret" |
     exact "KFthis" |
     exact "KFcbind" |
     exact "KFinits" |
     exact "KFeach" |
     exact "KFdtor" |
     exact "KFdtor_ret" |
     exact "KFnew" |
     exact "KFnew_ret" |
     exact "KFdmember" |
     exact "KFdelete" |
     exact "KFnew_bound" |
     exact "KFnew_arr" |
     exact "KFdelete_arr" |
     exact "KFdealloc" |
     exact "KFdtor_union" |
     exact "KFbindings" |
     exact "KFbvar" |
     exact "KFbbind" |
     exact "KFstatic" |
     exact "KFlabels" |
     exact "KFvb_inits" |
     exact "KFvb_call" |
     exact "KFvb_enter" |
     exact "KFvbcast" |
     exact "KFptr2int" |
     exact "KFarrloop_src" |
     exact "KFarrloop" |
     exact "KFvdtor" |
     exact "KFvdtor_ret" ].
Defined.
