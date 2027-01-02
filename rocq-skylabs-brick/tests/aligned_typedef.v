(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.dealias.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.semantics.types.
Require Import skylabs.lang.cpp.semantics.sub_module.

(** * Alignment attributes on typedefs

    A typedef that lowers the alignment of a scalar type carries it in
    [Trealigned], in its declaration, as the target of a pointer and as the type
    of a member. cpp2v stops with an error at the other uses of a typedef that
    changes an alignment (<<aligned_typedef_uses.t>>). C++ symbol names erase
    typedef alignment. *)

#[check_types]
cpp.prog source flags "-std=c++17 --target=x86_64-linux-gnu -Wno-gnu-alignof-expression" prog cpp:{{
typedef unsigned short u16a __attribute__((aligned(1)));
using chained = const u16a;
using restored __attribute__((aligned(2))) = const unsigned short;
typedef int *low_pointer __attribute__((aligned(1)));
using u16a_ptr = const u16a *;

void take_alias(u16a_ptr);
void take_pointer(low_pointer *);
extern const u16a *g_pointer;
struct Holder { low_pointer p; u16a *q; u16a a[2]; };

unsigned long a_plain() { return alignof(int); }
struct Under { char c; u16a u; };
static_assert(sizeof(Under) == 3 && alignof(Under) == 1, "under-aligned field");

unsigned long a_member(Under *p) { return alignof(p->c); }

void callback(u16a *);
void take_callback(void (*)(unsigned short *));
void pass_callback() { take_callback(callback); }
void (*convert_callback(void (*f)(u16a *)))(unsigned short *) { return f; }
}}.

Example typedefs_preserve_alignment :
  (fun n => source.(types) !! n) <$>
    ["u16a"; "chained"; "restored"; "low_pointer"; "u16a_ptr"]%cpp_name =
  (fun t => Some (Gtypedef t)) <$>
    [Trealigned 1 Tushort; Tconst (Trealigned 1 Tushort); Tconst Tushort;
     Trealigned 1 (Tptr Tint); Tptr (Tconst (Trealigned 1 Tushort))].
Proof. vm_compute. reflexivity. Qed.

(** A use of a typedef has the type that the typedef declares. *)
Definition params (tu : translation_unit) (n : name) : option (list type) :=
  match tu.(symbols) !! n with
  | Some (Ofunction f) => Some (map snd f.(f_params))
  | _ => None
  end.
Definition fields (tu : translation_unit) (n : name) : option (list type) :=
  match tu.(types) !! n with
  | Some (Gstruct s) => Some (map mem_type s.(s_fields))
  | _ => None
  end.

Example typedef_uses_preserve_alignment :
  [params source "take_alias(const unsigned short*)"; params source "take_pointer(int**)";
   option_map (fun o => [type_of_value o]) (source.(symbols) !! "g_pointer"%cpp_name);
   fields source "Holder"] =
  [Some [Tptr (Tconst (Trealigned 1 Tushort))]; Some [Tptr (Trealigned 1 (Tptr Tint))];
   Some [Tptr (Tconst (Trealigned 1 Tushort))];
   Some [Trealigned 1 (Tptr Tint); Tptr (Trealigned 1 Tushort); Tarray (Trealigned 1 Tushort) 2]].
Proof. vm_compute. reflexivity. Qed.

(** A [Trealigned] class type is not class-free: a class object can own
    fewer than [size_of] bytes. *)
Example realigned_class_not_class_free :
  map class_free_type
    [Trealigned 1 (Tnamed "Record"); Trealigned 16 (Tarray (Tnamed "Record") 2);
     Trealigned 1 Tushort] = [false; false; true].
Proof. reflexivity. Qed.

Example resolve_aligned_typedef_in_name :
  trace.runO (resolveValue source "callback(u16a*)") =
    Some "callback(unsigned short*)"%cpp_name.
Proof. vm_compute. reflexivity. Qed.

(** An under-aligned field gets a [Trealigned] type. *)
Example under_aligned_field_realigned :
  match source.(types) !! "Under"%cpp_name with
  | Some (Gstruct s) => Some (mem_type <$> s.(s_fields), s.(s_size), s.(s_alignment))
  | _ => None
  end = Some ([Tchar; Trealigned 1 Tushort], 3%N, 1%N).
Proof. vm_compute. reflexivity. Qed.

(** A variable declared at the erased type in one translation unit cannot be
    linked with an under-aligned definition in another: their symbols are
    incompatible, so no single [genv] models both units. *)
Example extern_realigned_incompatible :
  ObjValue_le (Ovar Tushort global_init.Extern)
              (Ovar (Trealigned 1 Tushort) global_init.NoInit) = false.
Proof. vm_compute. reflexivity. Qed.
