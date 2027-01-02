Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import stdpp.fin_maps.

(** * Names of template instances

The indices distinguish the unnamed structs in [p] and [q].
The keys distinguish the floating-point arguments of [w]. *)

cpp.prog tu flags "-std=c++20" prog cpp:{{
  struct { int a; } *p;
  struct { int a; } *q;
  template <class T> char v = 0;
  template <double D> char w = 0;
  char *r = &v<decltype(p)>;
  char *s = &v<decltype(q)>;
  char *t = &w<1.0>;
  char *u = &w<2.0>;
}}.

Example no_unsupported_symbol :
  List.existsb (fun kv => has_unsupportedN kv.1) (map_to_list tu.(symbols)) = false.
Proof. vm_compute. reflexivity. Qed.

Example indexed_records :
  List.forallb (fun n => if tu.(types) !! n is Some (Gstruct _) then true else false)
    ["[]@0"; "[]@1"]%cpp_name = true /\
  tu.(types) !! "[]@0{_ZTS3$_0}"%cpp_name = None /\
  tu.(types) !! "[]@1{_ZTS3$_1}"%cpp_name = None.
Proof. vm_compute. repeat split. Qed.

Example unsupported_types_quarantined :
  List.forallb (fun kv => negb (has_unsupportedN kv.1) || if kv.2 is Gunsupported _ then true else false)
    (map_to_list tu.(types)) = true.
Proof. vm_compute. reflexivity. Qed.

(** Symbols with ordinary names are kept. *)
Example ordinary_symbols_kept :
  is_Some (tu.(symbols) !! "r"%cpp_name) /\ is_Some (tu.(symbols) !! "t"%cpp_name).
Proof. split; vm_compute; eexists; reflexivity. Qed.

(** The two instances of [w] have distinct keys. *)
Example floating_arguments_kept :
  let w := Ninst (Nglobal (Nid "w")) [Aunsupported "StructuralValue"] in
  is_Some (tu.(symbols) !! Nkeyed w "_Z1wILd3ff0000000000000EE") /\
  is_Some (tu.(symbols) !! Nkeyed w "_Z1wILd4000000000000000EE").
Proof. split; vm_compute; eexists; reflexivity. Qed.

Example indexed_instances :
  tu.(symbols) !! "v<[]@0{_ZTS3$_0}*>"%cpp_name = None /\
  tu.(symbols) !! "v<[]@1{_ZTS3$_1}*>"%cpp_name = None /\
  tu.(dropped_symbols) = [] /\
  List.forallb (fun n =>
    bool_decide (is_Some (tu.(symbols) !! n)) &&
    bool_decide (length (List.filter (fun p => bool_decide (p.1 = n)) tu.(symbol_links)) = 1%nat))
    ["v<[]@0*>"; "v<[]@1*>"]%cpp_name = true.
Proof. vm_compute. repeat split. Qed.
