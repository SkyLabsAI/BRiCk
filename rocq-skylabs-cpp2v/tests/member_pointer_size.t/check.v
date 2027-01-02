Require Import skylabs.lang.cpp.cpp.

Require test.x64.
Require test.aarch64.
Require test.x32.
Require test.arm.
Require test.mingw.
Require test.unaligned.
Require test.address.

(** The classes of [tu] with one field: the name, the type of the field, and the
    size that Clang gives to the class. *)
Definition one_field_classes (tu : translation_unit) : list (name * type * N) :=
  omap (fun '(nm, gd) =>
    match gd with
    | Gstruct s =>
        match s.(s_bases), s.(s_virtuals), s.(s_fields) with
        | [], [], [m] => Some (nm, m.(mem_type), s.(s_size))
        | _, _, _ => None
        end
    | _ => None
    end) (NM.elements tu.(types)).
(** Those where BRiCk does not give the size of the class to the field. *)
Definition mismatches (tu : translation_unit) : list (name * type * N) :=
  filter (fun '(_, ty, sz) => size_of {| genv_tu := tu |} ty <> Some sz)
    (one_field_classes tu).

Abbreviation units := [x64.source; aarch64.source; x32.source; arm.source; mingw.source].

(** The 27 classes with a pointer to a member, and [C]. *)
Goal map (fun tu => length (one_field_classes tu)) units = repeat 28 5.
Proof. vm_compute. reflexivity. Qed.

Goal map mismatches units = repeat [] 5.
Proof. vm_compute. reflexivity. Qed.

(** The sizes themselves, for the types of [Data] and [Function]. *)
Goal map (fun tu => map (fun ty => size_of {| genv_tu := tu |} ty)
      ["int C::*"; "void (C::*)()"]%cpp_type) units =
  [[Some 8; Some 16]; [Some 8; Some 16]; [Some 4; Some 8]; [Some 4; Some 8];
   [Some 8; Some 16]]%N.
Proof. vm_compute. reflexivity. Qed.

(** cpp2v does not support pointers to [__unaligned] member functions. *)
Goal map (fun '(nm, _, _) => nm) (mismatches unaligned.source) =
  ["Function"; "FunctionAlias"]%cpp_name.
Proof. vm_compute. reflexivity. Qed.
Goal map (fun '(_, ty, _) => size_of {| genv_tu := unaligned.source |} ty)
    (mismatches unaligned.source) = [None; None].
Proof. vm_compute. reflexivity. Qed.

(** The size of [&C::x] in the function [x] of [address.cpp]. *)
Definition sizeof_address (nm : name) : option (option N) :=
  match address.source.(symbols) !! nm with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl (Sseq [Sreturn (Some (Esizeof (inr e) _))])) =>
          Some (size_of {| genv_tu := address.source |} (type_of e))
      | _ => None
      end
  | _ => None
  end.
Goal map sizeof_address
    ["data()"; "function()"; "static_function()"; "explicit_object()";
     "unaligned_function()"]%cpp_name =
  [Some (Some 8); Some (Some 16); Some (Some 8); Some (Some 8); Some None]%N.
Proof. vm_compute. reflexivity. Qed.
