Require Import skylabs.lang.cpp.cpp.
Require Import skylabs.lang.cpp.syntax.templates.

Require test.unit.
Require test.templates.

Definition field_types (fs : list Member) : list type := map mem_type fs.

Definition class_fields (nm : name) : option (list type) :=
  match unit.source.(types) !! nm with
  | Some (Gstruct s) => Some (field_types s.(s_fields))
  | _ => None
  end.

Goal class_fields "Data" = Some (repeat "int B::*"%cpp_type 7).
Proof. vm_compute. reflexivity. Qed.

Goal class_fields "Function" = Some (repeat "int (B::*)()"%cpp_type 3).
Proof. vm_compute. reflexivity. Qed.

Goal class_fields "Derived" = Some (repeat "int D::*"%cpp_type 2).
Proof. vm_compute. reflexivity. Qed.

Goal class_fields "Forward" = Some ["int Incomplete::*"%cpp_type].
Proof. vm_compute. reflexivity. Qed.

Goal class_fields "Instance" = Some (repeat (Tmember_pointer "Tpl<B>" Tint) 2).
Proof. vm_compute. reflexivity. Qed.

Goal class_fields "Tpl<B>" =
  Some [Tint; Tmember_pointer "B" Tint; Tmember_pointer "Tpl<B>" Tint;
        Tmember_pointer "Tpl<B*>" Tint; Tmember_pointer "B" Tint; Tmember_pointer "B" Tint].
Proof. vm_compute. reflexivity. Qed.

Definition global_type (nm : name) : option type :=
  match unit.source.(symbols) !! nm with
  | Some (Ovar ty _) => Some ty
  | _ => None
  end.
Goal map global_type ["pm"; "pf"; "ppm"]%cpp_name =
  [Some "int B::*"; Some "int (B::*)()"; Some (Tptr "int B::*")]%cpp_type.
Proof. vm_compute. reflexivity. Qed.

(** The class [N] of [local] has the name of its definition in the types of the
    two variables and in the name of the member. *)
Goal match unit.source.(symbols) !! "local()"%cpp_name with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl (Sseq ss)) => Some (omap (fun s =>
          match s with
          | Sdecl [Dvar _ (Tmember_pointer (Tnamed cls) _) (Some e)] =>
              Some (match e with
                    | Eglobal_member (Nscoped cls' _) _ => bool_decide (cls = cls')
                    | _ => true
                    end, bool_decide (is_Some (unit.source.(types) !! cls)))
          | _ => None
          end) ss)
      | _ => None
      end
  | _ => None
  end = Some [(true, true); (true, true)].
Proof. vm_compute. reflexivity. Qed.

(** In a template, a class that depends on a parameter stays as the program
    wrote it. *)
Goal omap (fun '(_, t) =>
    match t.(template_value) with
    | Gstruct s => Some (field_types s.(s_fields))
    | _ => None
    end) (NM.elements templates.templates.(mtypes)) =
  [[Tint; Tmember_pointer (Tparam "T") Tint; Tmember_pointer (Tnamed (Ninst "Tpl" [Atype (Tparam "T")])) Tint;
    Tmember_pointer (Tnamed (Ninst "Tpl" [Atype (Tptr (Tparam "T"))])) Tint;
    Tmember_pointer "B" Tint; Tmember_pointer "B" Tint]].
Proof. vm_compute. reflexivity. Qed.
