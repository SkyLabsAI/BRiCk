(* Copyright (c) 2026 SkyLabs AI, Inc. *)
Require Export Stdlib.Array.PArray.
Require Import skylabs.prelude.avl.
Require Export skylabs.prelude.parray.
Require skylabs.lang.cpp.syntax.templates.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.syntax.untemp.
Require Export skylabs.lang.cpp.syntax.locations.
Require Import skylabs.lang.cpp.syntax.mcore.

(** The printer puts only the payload under [fun L => ...]. Do not make
    the AVL tree, its key comparisons or its insertion proofs depend on L. *)
Module Values.
  Definition Dvariable := Ovar.
  Definition Dfunction := Ofunction.
  Definition Dmethod (static : bool) (f : Method) :=
    if static then Ofunction (static_method f) else Omethod f.
  Definition Dconstructor := Oconstructor.
  Definition Ddestructor := Odestructor.
  Definition Dstruct (s : option Struct) := if s is Some s then Gstruct s else Gtype.
  Definition Dunion (u : option Union) := if u is Some u then Gunion u else Gtype.
  Definition Dtypedef := Gtypedef.
  Definition Denum (u : type) (cs : list ident) (bits : option (N * N)) :=
    Genum u cs ((fun '(pos, neg) => enum_range_of_bits pos neg) <$> bits).
  Definition Denum_constant (gn : globname) (ut : exprtype) (v : N + Z) (_ : option Expr) :=
    let v := match v with inl n => Echar n ut | inr z => Eint z ut end in
    let t := Tenum gn in Gconstant t (Some (Ecast (Cintegral t) v)).
End Values.

Module LocatedStatic.
  Module Builder := parser.translation_unit.Build Located.
  Include Builder.
  Include parser.Implicits Builder.
  Definition Lsymbol (n : name) (v : Ls -> ObjValue) := store_symbol n v.
  Definition Ltype (n : name) (v : Ls -> GlobDecl) :=
    let checked := match v no_locations with
      | Gstruct s => record_or_dup_fields n s.(s_fields) Gtype
      | Gunion u => record_or_dup_fields n u.(u_fields) Gtype
      | _ => Gtype
      end in
    match checked with
    | Gunsupported msg => _types n (Gunsupported msg)
    | _ => store_type n v
    end.
  Definition Dtype n := _types n Gtype.
  Definition Dunsupported n msg := _types n (Gunsupported msg).
  Definition Dopaque n o := _types n (Gopaque o).
  Definition Dinline_namespace ns child := _value_alias ns (Nscoped ns (Nid child)).
  Definition Dusing_namespace := _value_alias.
  Definition Dglobal_using_namespace := _global_alias.
  Definition Dstatic_assert := _static_assert.
  Definition result_type : Type := Located.result * dup_info.
End LocatedStatic.

Register LocatedStatic.t as skylabs.lang.cpp.parser.translation_unit.located.t.
Register LocatedStatic._skip as skylabs.lang.cpp.parser.translation_unit.located.skip.
Register LocatedStatic.decls as skylabs.lang.cpp.parser.translation_unit.located.decls.
Register LocatedStatic.result_type as skylabs.lang.cpp.parser.translation_unit.located.result_type.

Module LocatedTemplates.
  Record result := make {
    symbols : TM.t (Ls -> template MObjValue);
    types : TM.t (Ls -> template MGlobDecl);
    aliases : Malias_table;
    instances : Minstance_table
  }.
  #[local] Notation S := (TM.Raw.tree (Ls -> template MObjValue)).
  #[local] Notation T := (TM.Raw.tree (Ls -> template MGlobDecl)).
  #[local] Notation A := (TM.Raw.tree (template Mtype)).
  #[local] Notation I := (NM.Raw.tree Mtpreinst).
  Definition t := S -> T -> A -> I -> (S -> T -> A -> I -> result) -> result.
  Definition skip : t := fun s t a i k => k s t a i.
  Fixpoint build (ds : list t) : t :=
    match ds with
    | [] => skip
    | d :: ds => fun s t a i k => d s t a i (fun s t a i => build ds s t a i k)
    end.
  Definition result_type : Type := result * parser.translation_unit.dup_info.
  Definition decls (ds : PArray.array t) (_ : abi.t) : result_type :=
    (build (PArray.to_list ds) ∅ ∅ ∅ ∅ (fun s t a i =>
      make (TM.from_raw s) (TM.from_raw t) (TM.from_raw a) (NM.from_raw i)), []).
  Definition close (mt : result) : templates.Mtranslation_unit :=
    templates.Build_Mtranslation_unit (Located.close_map mt.(symbols))
      (Located.close_map mt.(types)) mt.(aliases) mt.(instances).

  #[local] Notation params := (list (Mtemp_param * option temp_arg)).
  Definition Lsymbol (ps : params) (n : Mname) (v : Ls -> ObjValue) : t :=
    fun s t a i k => k (<[n := fun L => Template ps (v L)]> s) t a i.
  Definition Ltype (ps : params) (n : Mname) (v : Ls -> GlobDecl) : t :=
    fun s t a i k => k s (<[n := fun L => Template ps (v L)]> t) a i.
  Definition Dtemplated_type ps n := Ltype ps n (fun _ => Gtype).
  Definition Dtemplated_unsupported n msg := Ltype [] n (fun _ => Gunsupported msg).
  Definition Dtemplated_typedef (ps : params) (n : Mname) (ty : Mtype) : t :=
    fun s t a i k => k s t (<[n := Template ps ty]> a) i.
  Definition Dtemplated_static_assert (_ : option bs) (_ : MExpr) := skip.
  Definition Dinstantiation (c n : Mname) (xs : list Mtemp_arg) : t :=
    match trace.run (untempN c) with
    | inl _ => skip
    | inr c => fun s t a i k => k s t a (<[c := TPreInst n xs]> i)
    end.
  Definition Dname (_ _ : Mname) := skip.
End LocatedTemplates.

Register LocatedTemplates.t as skylabs.lang.cpp.parser.translation_unit.templates.t.
Register LocatedTemplates.skip as skylabs.lang.cpp.parser.translation_unit.templates.skip.
Register LocatedTemplates.decls as skylabs.lang.cpp.parser.translation_unit.templates.decls.
Register LocatedTemplates.result_type as skylabs.lang.cpp.parser.translation_unit.templates.result_type.
Register LocatedTemplates.Lsymbol as skylabs.lang.cpp.parser.translation_unit.templates.symbol.
Register LocatedTemplates.Ltype as skylabs.lang.cpp.parser.translation_unit.templates.type.

Definition located_with_templates (tu : Located.result) (mt : LocatedTemplates.result) :=
  Located.make tu.(Located.symbols) tu.(Located.types) tu.(Located.aliases)
    tu.(Located.asserts) tu.(Located.abi) tu.(Located.dropped)
    mt.(LocatedTemplates.symbols) mt.(LocatedTemplates.types)
    mt.(LocatedTemplates.aliases) mt.(LocatedTemplates.instances).
