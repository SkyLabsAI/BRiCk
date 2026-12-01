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

    An object typedef carries its alignment in [Trealigned], in its
    declaration and in each use. Scalar typedef alignment also affects
    layout and accesses. C++ symbol names erase typedef alignment.

    The static assertions check Clang's values for <<alignof>> and record
    layout. cpp2v emits the constant Clang computes for <<alignof>> of an
    aligned typedef, and prints a field with [Trealigned] when its offset
    falls below the alignment of its type. [check_types] checks the
    conversions between function pointer types that differ in the alignment
    of a parameter's pointee. *)

#[check_types]
cpp.prog source flags "-std=c++17 --target=x86_64-linux-gnu -Wno-gnu-alignof-expression" prog cpp:{{
typedef int X __attribute__((aligned(16)));
typedef unsigned short u16a __attribute__((aligned(1)));
using chained = const u16a;
using restored __attribute__((aligned(2))) = chained;

struct Record { int i; };
typedef Record low_record __attribute__((aligned(1)));
using record_ptr = const low_record *;
using restored_record __attribute__((aligned(4))) = const low_record;
union Union { int i; };
using high_union __attribute__((aligned(16))) = Union;
typedef short high_array[3] __attribute__((aligned(16)));
using array_alias = high_array;
typedef const short const_array[2] __attribute__((aligned(16)));
using const_array_ptr = const const_array *;
using volatile_array = volatile high_array;
using low_records = low_record[2];
struct Forward;
using forward_alias __attribute__((aligned(8))) = Forward;
typedef int open_array[] __attribute__((aligned(16)));
using reference_alias __attribute__((aligned(8))) = Record&;

void take_alias(record_ptr);
void take_record(const low_record *);
void take_union(high_union *);
void take_array(const_array_ptr, high_array &);
const low_record *g_record;
struct Holder { high_union *u; low_records *rs; };

void decl_only(unsigned short *);
void decl_only(u16a *);
void call_decl_only(u16a *p) { decl_only(p); }
void defined(unsigned short *);
void call_defined(unsigned short *p) { defined(p); }
void defined(u16a *) {}

unsigned short *give_ptr();
unsigned short *keep_ptr() { return give_ptr(); }
u16a *give_ptr() { return nullptr; }

unsigned short &give_ref();
unsigned short &keep_ref() { return give_ref(); }
u16a &give_ref() { static u16a n; return n; }

unsigned short &&give_rref();
unsigned short &&keep_rref() { return give_rref(); }
u16a &&give_rref() { static u16a n; return static_cast<u16a&&>(n); }

struct Calls {
  Calls(unsigned short *);
  void member(unsigned short *);
  static void stat(unsigned short *);
  void operator()(unsigned short *);
};
void operator+(const Calls&, unsigned short *);
void *operator new(__SIZE_TYPE__, unsigned short *);
void call_members(Calls &c, unsigned short *p) {
  Calls local(p);
  c.member(p);
  c.stat(p);
  c(p);
  c + p;
  new (p) char;
}
Calls::Calls(u16a *) {}
void Calls::member(u16a *) {}
void Calls::stat(u16a *) {}
void Calls::operator()(u16a *) {}
void operator+(const Calls&, u16a *) {}
void *operator new(__SIZE_TYPE__, u16a *p) { return p; }

static_assert(sizeof(X) == 4 && alignof(X) == 16, "over-aligned typedef");
static_assert(sizeof(u16a) == 2 && alignof(u16a) == 1, "under-aligned typedef");
unsigned long a_over() { return alignof(X); }
unsigned long a_under() { return alignof(u16a); }
unsigned long a_plain() { return alignof(int); }
struct Over { char c; X x; };
static_assert(sizeof(Over) == 32 && alignof(Over) == 16, "over-aligned field");
struct Under { char c; u16a u; };
static_assert(sizeof(Under) == 3 && alignof(Under) == 1, "under-aligned field");

#pragma pack(push, 4)
struct Capped { char c; X x; };
#pragma pack(pop)
static_assert(alignof(Capped) == 4, "capped record");
static_assert(__builtin_offsetof(Capped, x) == 4, "capped field");
unsigned long a_capped(Capped *p) { return alignof(p->x); }

struct Callee { int i; };
typedef Callee low_callee __attribute__((aligned(1)));
void callback(low_callee *);
void take_callback(void (*)(Callee *));
void pass_callback() { take_callback(callback); }
void (*convert_callback(void (*f)(low_callee *)))(Callee *) { return f; }
}}.

Example typedefs_preserve_alignment :
  (fun n => source.(types) !! n) <$> ["X"; "u16a"; "chained"; "restored"]%cpp_name =
  [Some (Gtypedef (Trealigned 16 Tint)); Some (Gtypedef (Trealigned 1 Tushort));
   Some (Gtypedef (Tconst (Trealigned 1 Tushort))); Some (Gtypedef (Tconst Tushort))].
Proof. vm_compute. reflexivity. Qed.

Example aggregate_typedefs_preserve_alignment :
  (fun n => source.(types) !! n) <$>
    ["low_record"; "record_ptr"; "restored_record"; "high_union"; "high_array";
     "array_alias"; "const_array"; "const_array_ptr"; "volatile_array";
     "low_records"; "forward_alias"; "open_array"; "reference_alias"]%cpp_name =
  (fun t => Some (Gtypedef t)) <$>
    [Trealigned 1 (Tnamed "Record"); Tptr (Tconst (Trealigned 1 (Tnamed "Record")));
     Tconst (Tnamed "Record"); Trealigned 16 (Tnamed "Union");
     Trealigned 16 (Tarray Tshort 3); Trealigned 16 (Tarray Tshort 3);
     Trealigned 16 (Tarray (Tconst Tshort) 2);
     Tptr (Trealigned 16 (Tarray (Tconst Tshort) 2));
     Trealigned 16 (Tarray (Tvolatile Tshort) 3);
     Tarray (Trealigned 1 (Tnamed "Record")) 2; Trealigned 8 (Tnamed "Forward");
     Trealigned 16 (Tincomplete_array Tint); Tref (Tnamed "Record")].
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

Example aggregate_typedef_uses_preserve_alignment :
  let record_ptr := Tptr (Tconst (Trealigned 1 (Tnamed "Record"))) in
  [params source "take_alias(const Record*)"; params source "take_record(const Record*)";
   params source "take_union(Union*)";
   params source "take_array(const short(*)[2], short(&)[3])";
   option_map (fun o => [type_of_value o]) (source.(symbols) !! "g_record"%cpp_name);
   fields source "Holder"] =
  [Some [record_ptr]; Some [record_ptr];
   Some [Tptr (Trealigned 16 (Tnamed "Union"))];
   Some [Tptr (Trealigned 16 (Tarray (Tconst Tshort) 2));
         Tref (Trealigned 16 (Tarray Tshort 3))];
   Some [record_ptr];
   Some [Tptr (Trealigned 16 (Tnamed "Union"));
         Tptr (Tarray (Trealigned 1 (Tnamed "Record")) 2)]].
Proof. vm_compute. reflexivity. Qed.

(** A [Trealigned] class type is not class-free: a class object can own
    fewer than [size_of] bytes. *)
Example realigned_class_not_class_free :
  map class_free_type
    [Trealigned 1 (Tnamed "Record"); Trealigned 16 (Tarray (Tnamed "Record") 2);
     Trealigned 1 Tushort] = [false; false; true].
Proof. reflexivity. Qed.

Example resolve_aligned_typedef_in_name :
  trace.runO (resolveValue source "decl_only(u16a*)") =
    Some "decl_only(unsigned short*)"%cpp_name.
Proof. vm_compute. reflexivity. Qed.

Definition returned (tu : translation_unit) (n : name) : option Expr :=
  match tu.(symbols) !! n with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl (Sseq [Sreturn (Some e)])) => Some e
      | _ => None
      end
  | _ => None
  end.

(** <<alignof>> of an attributed typedef is Clang's constant; other
    <<alignof>> expressions are unchanged. *)
Example alignof_attributed_is_constant :
  returned source <$> ["a_over()"; "a_under()"; "a_plain()"]%cpp_name =
  [Some (Eint 16 Tulong); Some (Eint 1 Tulong); Some (Ealignof (inl Tint) Tulong)].
Proof. vm_compute. reflexivity. Qed.

(** An over-aligned field only raises the record's alignment. *)
Example over_aligned_field_layout :
  (source.(types) !! "Over"%cpp_name ≫= GlobDecl_size_of source.(abi),
   source.(types) !! "Over"%cpp_name ≫= GlobDecl_align_of source.(abi)) =
  (Some 32%N, Some 16%N).
Proof. vm_compute. reflexivity. Qed.

(** An under-aligned field gets a [Trealigned] type. *)
Example under_aligned_field_realigned :
  match source.(types) !! "Under"%cpp_name with
  | Some (Gstruct s) => Some (mem_type <$> s.(s_fields), s.(s_size), s.(s_alignment))
  | _ => None
  end = Some ([Tchar; Trealigned 1 Tushort], 3%N, 1%N).
Proof. vm_compute. reflexivity. Qed.

(** The record layout caps the alignment of a field below its typedef: the
    field has the alignment of the layout, and <<alignof>> of the field is
    Clang's constant. *)
Example capped_field_realigned :
  (match source.(types) !! "Capped"%cpp_name with
   | Some (Gstruct s) => Some (mem_type <$> s.(s_fields), s.(s_alignment))
   | _ => None
   end,
   returned source "a_capped(Capped*)") =
  (Some ([Tchar; Trealigned 4 Tint], 4%N), Some (Eint 4 Tulong)).
Proof. vm_compute. reflexivity. Qed.

(** A variable declared at the erased type in one translation unit cannot be
    linked with an under-aligned definition in another: their symbols are
    incompatible, so no single [genv] models both units. *)
Example extern_realigned_incompatible :
  ObjValue_le (Ovar Tushort global_init.Extern)
              (Ovar (Trealigned 1 Tushort) global_init.NoInit) = false.
Proof. vm_compute. reflexivity. Qed.
