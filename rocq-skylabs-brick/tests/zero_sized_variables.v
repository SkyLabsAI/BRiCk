(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import stdpp.fin_maps.

(** * Variables whose size may be 0

GNU zero-length arrays make complete objects of size 0, and Clang can put two
of them at one address: the globals [g1] and [g2] below have the same address
at -O0 and at -O2. BRiCk gives distinct globals distinct pointers
([global_ptr_inj]), so [cpp.prog] drops each variable whose size may be 0
([maybe_zero_sized_type]) and records it in [dropped_symbols]. This includes
declarations whose size this unit cannot know: incomplete arrays and
incomplete or unsupported classes. *)

cpp.prog tu flags "-std=c++20 --target=x86_64-linux-gnu -Wno-zero-length-array" prog cpp:{{
  struct ZO { int b[0]; };
  union UZ { int b[0]; };
  struct Hdr { int n; int data[0]; };

  ZO g1;
  ZO g2;
  const ZO cg = {};
  extern ZO ext;
  UZ u0;
  int a0[0];
  int a30[3][0];
  ZO zarr[3];

  // The size of an opaque class (here, because of the bit-field) is 0.
  struct ZB { int : 0; int b[0]; };
  ZB gb;
  // Alignment and attributes do not change the size.
  typedef ZO AZO __attribute__((aligned(16)));
  AZO galigned;
  typedef ZO MZO __attribute__((may_alias));
  MZO gattr;
  // Another unit can define these with size 0.
  extern int ea[];
  struct Inc;
  extern Inc einc;
  // An unnamed class at global scope is unsupported, so its size is not known.
  struct { int b[0]; } ganon;

  Hdr h;
  extern int ex;
  extern int ea3[3];
  extern Hdr eh;
  int x;
  ZO *pz = &g1;
  int (*pa)[0] = &a0;
}}.

Definition dropped : list name :=
  [ "g1"; "g2"; "cg"; "ext"; "u0"; "a0"; "a30"; "zarr"
  ; "gb"; "galigned"; "gattr"; "ea"; "einc"; "ganon" ]%cpp_name.

(** The variables of size 0 are not symbols. *)
Example zero_sized_dropped :
  List.forallb (fun n => bool_decide (tu.(symbols) !! n = None)) dropped = true.
Proof. vm_compute. reflexivity. Qed.

(** [decls] records each of them once, in [dropped_symbols]. *)
Example zero_sized_recorded :
  bool_decide (NoDup tu.(dropped_symbols)) &&
  List.forallb (fun n => bool_decide (n ∈ tu.(dropped_symbols))) dropped = true.
Proof. vm_compute. reflexivity. Qed.

(** Variables of non-zero size are kept, also when they contain a zero-length
    array or point to an object of size 0. The class [ZO] is kept too. *)
Example others_kept :
  is_Some (tu.(symbols) !! "h"%cpp_name) /\ is_Some (tu.(symbols) !! "x"%cpp_name) /\
  is_Some (tu.(symbols) !! "pz"%cpp_name) /\ is_Some (tu.(symbols) !! "pa"%cpp_name) /\
  is_Some (tu.(symbols) !! "ex"%cpp_name) /\ is_Some (tu.(symbols) !! "ea3"%cpp_name) /\
  is_Some (tu.(symbols) !! "eh"%cpp_name) /\ is_Some (tu.(types) !! "ZO"%cpp_name).
Proof. repeat split; vm_compute; eexists; reflexivity. Qed.

(** The support report gives the reason. *)
Example report_reason :
  List.map supported.report.unsupported (supported.report.run tu ["g1"]%pstring) =
  [[supported.report.dropped_zero_sized_gap]].
Proof. vm_compute. reflexivity. Qed.
