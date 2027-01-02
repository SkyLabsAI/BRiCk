(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)

(** * An executable memory for the abstract machine

Claude (an AI model of Anthropic) wrote this file.

[xmem] is a memory with a function for each operation of [MachineMem], and
[xmem_mem] is the instance of [MachineMem] that these functions give. The
runner ([run.v]) uses the functions.

The model:

- The memory is a set of blocks. A block has a number [n], the base address
  [n * 2^32] and a size in bytes. A block is never used again after its end.
- A scalar object is a cell at its address: its type, its value ([Vundef]
  for an uninitialized object) and its constness.
- The storage of an object of class type is an entry at its address with the
  class and a state ([xstate]).
- The dynamic type of an object ([mem_derivation]) is an entry at its
  address with the class and the path.
- The code of a function is an entry at its address.

The memory finds an object by the address of the pointer ([ptr_vaddr]). Thus
it needs pointers that have addresses, and it does not see the difference
between two pointers with one address.

Limits (each one is a difference from C++):

- The memory has no subobjects. A block is one complete object, and a
  pointer is used through its address only. So the bounds of pointer
  arithmetic are the bounds of the block, not of the array or the member
  that the pointer is in, and an access finds the cell at the address. For
  <<struct X { int x[2]; int y; } v;>> the runner reads and writes [v.y]
  through <<v.x[2]>> and through <<int *p = v.x; p[2]>>, and it accepts
  <<v.x + 3>>; C++ makes each of them undefined ([expr.add]/4,
  [basic.compound]/3). Impact: the runner misses this undefined behavior;
  the result of a program without undefined behavior does not change. The
  pointers of [PTRS_IMPL] have the path of offsets, so a check of the array
  of the last offset is possible; it is not done.
- Pointer arithmetic uses the pointee type for the offset only: it does not
  check that this type is similar to the type of the array elements
  ([expr.add]/6).
- A class object has no lifetime state apart from its cells: the runner
  does not report a member access before the constructor or after the
  destructor, or a second destructor call whose body touches no cell.
- Undefined behavior that the memory does not report: an access through an
  inactive member of a union whose type and address are those of an object of
  the active member (<<union { int a; int b; }>>), or whose type is
  <<char>> or <<unsigned char>>; an lvalue for the position after the last
  element of an array ([x_ref]); a null or invalid pointer as the argument of
  <<memcpy>>, <<memmove>>, <<memset>> or <<memcmp>> with the size 0; a new
  object in the storage of a <<const>> variable of class type.
- An access at a type that is not the type of the object gives [XUnsup],
  except for the signed and the unsigned type of one rank, and for the
  types <<char>> and <<unsigned char>>, which access the object
  representation.
- The object representation is that of x86-64 (little-endian), for the
  integer types, the character types, the floating-point types and the
  pointers. A byte of the memory is an integer, a byte of a pointer, or
  indeterminate ([xbyte]), as in the model [simple_pred]. An access at the
  type <<unsigned char>> gives the last two as raw bytes ([Vraw]). Thus a
  copy of each byte of a pointer gives the same pointer. A pointer that is
  read from other bytes (integers, or bytes of two pointers) is a pointer
  into the live block of the address that the bytes give. The bytes of the
  other values give [XUnsup].
- The memory does not keep the value of a padding byte ([XBpad]): the
  program can copy it, and another use gives [XUnsup].
- An access at the type <<char>> gives an integer also for a byte of a
  pointer: the byte of the address. [val_related] has raw bytes only for
  <<unsigned char>>.
- An access at a scalar type to storage from <<malloc>> that has no object
  in these bytes finds a new object of that type. The bytes of a NaN give
  [XUnsup]. A typed
  access to bytes that hold objects of another type gives [XUnsup].
- The union of the class [cls] has its state at its address: the active
  member ([XSunion]). The memory has objects only for the active member.
- Bit-fields give [XUnsup].
- A <<std::type_info>> object is added to the memory at its first use.
- The start of each block has the maximum alignment (2^32). So the memory does
  not report an object of a type with a higher alignment in a buffer of bytes.
- A <<va_list>> has the depth of the last call that read from it. So the
  memory does not report two calls at the same depth that read from one
  <<va_list>> (C17 7.16/3).
- [x_ref] does not check that the object is alive.

No lemma connects [xmem_mem] to [StateInterp] yet. *)

Require Import Stdlib.FSets.FMapPositive.

Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.model.opsem.machine.
Require Import skylabs.lang.cpp.model.opsem.exec.prim.

Module PM := PositiveMap.

#[local] Open Scope N_scope.
#[local] Open Scope pstring_scope.
#[local] Open Scope xres_scope.

(** A scalar object. *)
Record xcell : Type := XCellP
{ xc_ty : type
; xc_val : val
; xc_const : bool
; xc_part : list xbyte
  (* ^^ [nil] for an object with one value [xc_val]. Else the bytes of an
     object that has determinate and indeterminate bytes ([XBundef]) after a
     write to some of its bytes; then [xc_val] is [Vundef]: the value of
     the object is indeterminate ([basic.indet]/1). *) }.

Definition XCell (ty : type) (v : val) (cst : bool) : xcell := XCellP ty v cst nil.

(** The state of the storage of an object of class type: the machine keeps
    it ([Aalloc_obj]); the program owns it ([Aclaim_obj]); it is the fields
    of an object ([Aopen_struct]); it is an object of a union with the
    active member [oi] ([Aopen_union]). *)
Variant xstate : Set := XSkept | XSowned | XSopen | XSunion (oi : option nat).

(** The kind of a block: one scalar object, an array of scalar objects, the
    storage of an object of class type, or storage from an allocation
    function. *)
Variant xkind : Set := XKscalar | XKarray | XKobj | XKheap (k : alloc_kind).
#[global] Instance xkind_eq_dec : EqDecision xkind.
Proof. solve_decision. Defined.

(** The variable arguments of a call that a <<va_list>> did not read
    ([xl_args]), and the depths of the call that started the <<va_list>> and
    of the last call that read an argument from it. *)
Record xva_list : Type := XVaList
{ xl_args : list (type * ptr)
; xl_owner : nat
; xl_reader : nat }.

(** The variable arguments of a call ([VAalloc]), or a <<va_list>> object;
    [None]: its value is indeterminate. *)
Variant xva : Type :=
| XVargs (va : list (type * ptr))
| XVlist (l : option xva_list).

(** The numbers of the new blocks. The addresses of two objects have no
    order that C++ gives. So a new block gets the next number above the
    blocks at the bottom, or the next number below the blocks at the top
    ([xn_down]): each order of two objects is possible. The numbers from
    [blk_limit] are those of the global objects ([opsem_runner.ml]). *)
Record xnext : Type := XNext
{ xn_up : N
; xn_low : N
; xn_down : bool }.

Definition blk_limit : N := 1073741824. (* 2^30 *)

Record xmem : Type := XMem
{ xm_next : xnext
  (* ^^ the number of the next block *)
; xm_blocks : PM.t (N * xkind)
  (* ^^ the live blocks: the size and the kind, by block number *)
; xm_cells : PM.t xcell
  (* ^^ the scalar objects, by address *)
; xm_arrays : PM.t (type * N)
  (* ^^ the arrays that the machine keeps ([Aalloc_array]), by address *)
; xm_objs : PM.t (list (globname * xstate))
  (* ^^ the storage of the objects of class type, by address *)
; xm_vt : PM.t (list (globname * list globname))
  (* ^^ the dynamic types, by address *)
; xm_code : PM.t ObjValue
  (* ^^ the code, by address *)
; xm_new : PM.t (list type)
  (* ^^ the objects that new-expressions created: the allocated types, by
     address, the last one first. An object can have several records: a
     placement new-expression can put an object at the start of another one. [Tvoid]: a delete-expression ended the object, and its storage
     is not from an allocation function (a class-specific <<operator new>>
     gave a part of a variable). *)
; xm_zero : PM.t static_state
  (* ^^ the blocks with static storage duration, by block number: a new
     scalar object in such a block has the value of the zero initialization
     ([basic.start.static]/2). The state is the initialization state of a
     variable with block scope ([mem_static]). *)
; xm_vb : PM.t (list (globname * list (globname * N)))
  (* ^^ the addresses of the virtual bases of the objects of the classes
     with virtual bases ([vbase_ptr]), by address and class *)
; xm_va : PM.t xva
  (* ^^ the variable arguments of the calls and the <<va_list>> objects, by
     address *) }.

Definition xmem_empty : xmem :=
  XMem (XNext 1 (blk_limit - 1) false) (PM.empty _) (PM.empty _) (PM.empty _) (PM.empty _) (PM.empty _) (PM.empty _)
    (PM.empty _) (PM.empty _) (PM.empty _) (PM.empty _).

Definition set_next (f : xnext -> xnext) (m : xmem) : xmem :=
  XMem (f m.(xm_next)) m.(xm_blocks) m.(xm_cells) m.(xm_arrays) m.(xm_objs) m.(xm_vt) m.(xm_code) m.(xm_new) m.(xm_zero) m.(xm_vb) m.(xm_va).
Definition set_blocks (f : PM.t (N * xkind) -> PM.t (N * xkind)) (m : xmem) : xmem :=
  XMem m.(xm_next) (f m.(xm_blocks)) m.(xm_cells) m.(xm_arrays) m.(xm_objs) m.(xm_vt) m.(xm_code) m.(xm_new) m.(xm_zero) m.(xm_vb) m.(xm_va).
Definition set_cells (f : PM.t xcell -> PM.t xcell) (m : xmem) : xmem :=
  XMem m.(xm_next) m.(xm_blocks) (f m.(xm_cells)) m.(xm_arrays) m.(xm_objs) m.(xm_vt) m.(xm_code) m.(xm_new) m.(xm_zero) m.(xm_vb) m.(xm_va).
Definition set_arrays (f : PM.t (type * N) -> PM.t (type * N)) (m : xmem) : xmem :=
  XMem m.(xm_next) m.(xm_blocks) m.(xm_cells) (f m.(xm_arrays)) m.(xm_objs) m.(xm_vt) m.(xm_code) m.(xm_new) m.(xm_zero) m.(xm_vb) m.(xm_va).
Definition set_objs (f : PM.t (list (globname * xstate)) -> PM.t (list (globname * xstate)))
    (m : xmem) : xmem :=
  XMem m.(xm_next) m.(xm_blocks) m.(xm_cells) m.(xm_arrays) (f m.(xm_objs)) m.(xm_vt) m.(xm_code) m.(xm_new) m.(xm_zero) m.(xm_vb) m.(xm_va).
Definition set_vt (f : PM.t (list (globname * list globname)) ->
                       PM.t (list (globname * list globname))) (m : xmem) : xmem :=
  XMem m.(xm_next) m.(xm_blocks) m.(xm_cells) m.(xm_arrays) m.(xm_objs) (f m.(xm_vt)) m.(xm_code) m.(xm_new) m.(xm_zero) m.(xm_vb) m.(xm_va).
Definition set_code (f : PM.t ObjValue -> PM.t ObjValue) (m : xmem) : xmem :=
  XMem m.(xm_next) m.(xm_blocks) m.(xm_cells) m.(xm_arrays) m.(xm_objs) m.(xm_vt) (f m.(xm_code)) m.(xm_new) m.(xm_zero) m.(xm_vb) m.(xm_va).

Definition set_zero (f : PM.t static_state -> PM.t static_state) (m : xmem) : xmem :=
  XMem m.(xm_next) m.(xm_blocks) m.(xm_cells) m.(xm_arrays) m.(xm_objs) m.(xm_vt) m.(xm_code)
    m.(xm_new) (f m.(xm_zero)) m.(xm_vb) m.(xm_va).
Definition set_new (f : PM.t (list type) -> PM.t (list type)) (m : xmem) : xmem :=
  XMem m.(xm_next) m.(xm_blocks) m.(xm_cells) m.(xm_arrays) m.(xm_objs) m.(xm_vt) m.(xm_code)
    (f m.(xm_new)) m.(xm_zero) m.(xm_vb) m.(xm_va).

Definition set_vb (f : PM.t (list (globname * list (globname * N))) ->
                       PM.t (list (globname * list (globname * N)))) (m : xmem) : xmem :=
  XMem m.(xm_next) m.(xm_blocks) m.(xm_cells) m.(xm_arrays) m.(xm_objs) m.(xm_vt) m.(xm_code)
    m.(xm_new) m.(xm_zero) (f m.(xm_vb)) m.(xm_va).

Definition set_va (f : PM.t xva -> PM.t xva) (m : xmem) : xmem :=
  XMem m.(xm_next) m.(xm_blocks) m.(xm_cells) m.(xm_arrays) m.(xm_objs) m.(xm_vt) m.(xm_code)
    m.(xm_new) m.(xm_zero) m.(xm_vb) (f m.(xm_va)).

(** [f] for each number from 0 to [n - 1], in this order. *)
Definition foldN {A} (f : A -> N -> A) (n : N) (a : A) : A :=
  (N.iter n (fun ia => (N.succ ia.1, f ia.2 ia.1)) (0%N, a)).2.

(** ** Addresses *)

Definition xkey (a : N) : positive := N.succ_pos a.

(** The base address of the block [n], and the block of an address. *)
Definition blk_base (n : N) : N := N.shiftl n 32.
(** The run made the block [n]. The block can be dead. *)
Definition blk_issued (m : xmem) (n : N) : bool :=
  let '(XNext up low _) := m.(xm_next) in
  bool_decide (n < up) || bool_decide (low < n) && bool_decide (n < blk_limit).
(** The order of the next blocks: see [xnext]. *)
Definition set_down (b : bool) : xmem -> xmem :=
  set_next (fun nx => XNext nx.(xn_up) nx.(xn_low) b).
Definition blk_of (a : N) : N := N.shiftr a 32.

(** An entry for a class in a list of entries at one address. *)
(** The type of a record of [xm_new]: the mark of [ENplaced] ([x_end_new]) is
    a reference to the type. *)
Definition new_type (t : type) : type := if t is Tref t then t else t.
Definition new_at (m : xmem) (a : N) : list type := default nil (PM.find (xkey a) m.(xm_new)).
Definition new_set (a : N) (l : list type) : xmem -> xmem :=
  set_new (match l with nil => PM.remove (xkey a) | _ => PM.add (xkey a) l end).

Definition assoc_get {A} (cls : globname) (l : list (globname * A)) : option A :=
  snd <$> List.find (fun e => bool_decide (e.1 = cls)) l.
Definition assoc_del {A} (cls : globname) (l : list (globname * A)) : list (globname * A) :=
  List.filter (fun e => negb (bool_decide (e.1 = cls))) l.
Definition assoc_set {A} (cls : globname) (x : A) (l : list (globname * A)) : list (globname * A) :=
  (cls, x) :: assoc_del cls l.

Definition pm_get {A} (a : N) (cls : globname) (t : PM.t (list (globname * A))) : option A :=
  match PM.find (xkey a) t with
  | Some l => assoc_get cls l
  | None => None
  end.
Definition pm_set {A} (a : N) (cls : globname) (x : A) (t : PM.t (list (globname * A)))
    : PM.t (list (globname * A)) :=
  PM.add (xkey a) (assoc_set cls x (default nil (PM.find (xkey a) t))) t.
Definition pm_del {A} (a : N) (cls : globname) (t : PM.t (list (globname * A)))
    : PM.t (list (globname * A)) :=
  match PM.find (xkey a) t with
  | Some l => PM.add (xkey a) (assoc_del cls l) t
  | None => t
  end.

(** The alignment of a type. [align_of] has no definition: the OCaml code
    of the runner defines it as this function. It is the alignment of the Itanium ABI
    for x86-64: the size for the scalar types, and the alignment that the
    AST gives for the classes. *)
Fixpoint x_align_of (σ : genv) (ty : type) : option N :=
  match ty with
  | Tqualified _ t => x_align_of σ t
  | Trealigned n t => Some n
  | Tarray t _ | Tincomplete_array t | Tvariable_array t _ => x_align_of σ t
  | Tnamed cls =>
      match (genv_tu σ).(types) !! cls with
      | Some (Gstruct st) => Some st.(s_alignment)
      | Some (Gvstruct vs) => Some vs.(vs_struct).(s_alignment)
      | Some (Gunion u) => Some u.(u_alignment)
      | Some (Genum t _ _) => size_of σ t
      | _ => None
      end
  | Tenum cls =>
      match (genv_tu σ).(types) !! cls with
      | Some (Genum t _ _) => size_of σ t
      | _ => None
      end
  (* A pointer to a member function has two words, with the alignment of one. *)
  | Tref _ | Trv_ref _ | Tmember_pointer _ _ => Some (pointer_size σ)
  | Tfunction _ | Tvoid => None
  | _ => size_of σ ty
  end.

(** The value of the zero initialization of a scalar object. *)
Definition zero_val (tu : translation_unit) (ty : type) : val :=
  match drop_qualifiers ty with
  | Tmember_pointer _ _ => default Vundef (mptr_null ty)
  | _ => default Vundef (zero_init_val tu ty)
  end.

Section mem.
  Context (σ : genv) `{RB : RawBytes}.

  (** The pointer to the base of a new block at the address [a]: a pointer
      to a global object without a name. The model of the pointers gives the
      address of a global object by its name ([global_ptr_encode_vaddr]). The
      runner needs that this address is [a] for the name [Nanon a]: its OCaml
      code replaces the definition of the model with one that does so. *)
  Definition xptr (a : N) : ptr :=
    global_ptr (empty_tu (genv_abi σ)) (Nglobal (Nanon a)).

  Definition xaddr (p : ptr) : option N := ptr_vaddr (σ:=σ) p.

  (** The size of the storage of an object of type [ty]: at least one byte.
      A reference is stored as a pointer. *)
  Definition x_size (ty : type) : N :=
    match ty with
    | Tref _ | Trv_ref _ => pointer_size σ
    | _ => N.max 1 (default 1 (size_of σ ty))
    end.

  (** The bounds of the live block of the address [a]. *)
  Definition x_bounds_of (m : xmem) (a : N) : option (N * N) :=
    match PM.find (xkey (blk_of a)) m.(xm_blocks) with
    | Some (sz, _) => Some (blk_base (blk_of a), blk_base (blk_of a) + sz)
    | None => None
    end.

  (** The reason that the address [a] has no scalar object. *)
  Definition x_nocell {A} (m : xmem) (a : N) : xres A :=
    if bool_decide (a < blk_base 1) then
      XUb "an access through a null pointer ([expr.unary.op]/1)"
    else
      match PM.find (xkey (blk_of a)) m.(xm_blocks) with
      | Some (sz, _) =>
          if bool_decide (a < blk_base (blk_of a) + sz)
          then XUnsup "an access to storage without a scalar object of the machine at that address"
          else XUb "an access outside the bounds of the storage ([expr.add]/4)"
      | None =>
          if blk_issued m (blk_of a)
          then XUb "an access to an object after the end of its storage ([basic.stc.general]/4)"
          else XUnsup "an access to an object without storage in this translation unit"
      end.

  Definition x_cell (m : xmem) (p : ptr) : xres (N * xcell) :=
    match xaddr p with
    | None => XUnsup "an access through a pointer without an address"
    | Some a =>
        match PM.find (xkey a) m.(xm_cells) , PM.find (xkey (blk_of a)) m.(xm_blocks) with
        | Some c , Some _ => XOk (a, c)
        | _ , _ => x_nocell m a
        end
    end.

  Fixpoint x_no_bounds (t : type) : type :=
    match t with
    | Tptr t => Tptr (x_no_bounds t)
    | Tarray t _ | Tincomplete_array t => Tincomplete_array (x_no_bounds t)
    | _ => t
    end.

  (** The value [v] of an object of type [cty], for an access at the type
      [ty]. *)
  Definition x_view (cty ty : type) (v : val) : xres val :=
    let cty := forget_align (erase_qualifiers cty) in
    let ty := forget_align (erase_qualifiers ty) in
    if bool_decide (cty = ty) then XOk v else
    match drop_qualifiers cty , drop_qualifiers ty , v with
    | _ , _ , Vundef => XOk Vundef
    | Tnum sz _ , Tnum sz' sgn , Vint z =>
        if bool_decide (sz = sz') then
          XOk (Vint (match sgn with
                     | Signed => to_signed (int_rank.bitsize (genv_abi σ) sz) z
                     | Unsigned => to_unsigned (int_rank.bitsize (genv_abi σ) sz) z
                     end))
        else XUnsup "an access at a type that is not the type of the object"
    | Tptr t , Tptr t' , _ =>
        (* Similar types ([conv.qual]/2) are equal without qualifiers, up to
           the bounds of arrays. *)
        if bool_decide (x_no_bounds t = x_no_bounds t') then XOk v
        else XUnsup "an access to a pointer at another pointer type"
    | (Tref _ | Trv_ref _) , (Tref _ | Trv_ref _) , _ => XOk v
    | _ , _ , _ => XUnsup "an access at a type that is not the type of the object"
    end.

  (** The address [a] is in an object that a new-expression created. *)
  Definition x_in_new (m : xmem) (a : N) : bool :=
    existsb (fun '(k, tys) =>
        let r := N.pos k - 1 in
        bool_decide (blk_of r = blk_of a) && bool_decide (r <= a) &&
        existsb (fun ty => bool_decide (a < r + default 0 (size_of σ (new_type ty)))) tys)
      (PM.elements m.(xm_new)).

  (** The value of a new scalar object of type [ty] at the address [a]. The
      zero initialization of the storage of a variable is before the start of
      the program. It is not for an object that a new-expression creates
      there. *)
  Definition x_new_val (m : xmem) (a : N) (ty : type) : val :=
    match PM.find (xkey (blk_of a)) m.(xm_zero) with
    | Some _ =>
        if x_in_new m a then Vundef else
        zero_val (genv_tu σ) ty
    | None => Vundef
    end.

  (** ** Bytes

      The object representation of a scalar object ([basic.types.general]/4)
      is its value as an unsigned integer in little-endian order (x86-64).
      The runner has the representation of the integer types, of the
      character types, of the floating-point types (IEC 60559) and of the
      pointers. The bytes of a pointer that is not null are [XBptr]. *)

  (** The scalar types: an object of such a type is one cell. *)
  Definition x_scalar_ty (ty : type) : bool :=
    match drop_qualifiers ty with
    | Tnum _ _ | Tchar_ _ | Tbool | Tptr _ | Tfloat_ _ | Tenum _ | Tnullptr
    | Tmember_pointer _ _ => true
    | _ => false
    end.

  (** The [n] bytes from the address [a] are in one live block of storage
      that <<malloc>> gave. The storage of <<operator new>> is not
      included: a new-expression makes the objects there, and the machine
      has the state of a union in such storage. *)
  Definition x_heap_range (m : xmem) (a n : N) : bool :=
    match PM.find (xkey (blk_of a)) m.(xm_blocks) with
    | Some (sz, XKheap AKmalloc) => bool_decide (a + n <= blk_base (blk_of a) + sz)
    | _ => false
    end.

  (** The scalar object that has the byte at the address [a]: its address
      and the object. *)
  Definition x_cover (m : xmem) (a : N) : option (N * xcell) :=
    let try (j : N) :=
      if bool_decide (j <= a) then
        match PM.find (xkey (a - j)) m.(xm_cells) with
        | Some c => if bool_decide (j < x_size c.(xc_ty)) then Some (a - j, c) else None
        | None => None
        end
      else None in
    foldr (fun j acc => match try j with Some r => Some r | None => acc end) None (seqN 0 16).

  (** The byte [j] of the integer [n]. *)
  Definition x_nth_byte (n j : N) : N := N.land (N.shiftr n (8 * j)) 255.

  (** The object representation of the null pointer to member of type [ty]
      in the Itanium C++ ABI (2.3), as an integer: -1 for a data member, 0 for
      a member function. *)
  Definition x_mptr_null (ty : type) : N :=
    match drop_qualifiers ty with
    | Tmember_pointer _ t =>
        if abi.is_member_function t is Some true then 0 else 2 ^ (8 * x_size ty) - 1
    | _ => 0
    end.

  (** The object representation of the value [v] of type [ty], the first byte
      first. *)
  Definition x_repr (ty : type) (v : val) : xres (list xbyte) :=
    let bytes (f : N -> xbyte) := XOk (f <$> seqN 0 (x_size ty)) in
    let int (n : N) := bytes (fun j => XBval (x_nth_byte n j)) in
    match v with
    | Vundef => bytes (fun _ => XBundef)
    | Vraw r => XOk [raw_to r]
    | Vint z => int (Z.to_N (z `mod` 2 ^ Z.of_N (8 * x_size ty)))
    | Vchar n => int n
    | Vptr p => if bool_decide (p = nullptr) then int 0 else bytes (XBptr p)
    | Vfloat ft f =>
        (* C++ does not specify the sign and the payload of a NaN that an
           operation gives, and the processor and the model differ there. *)
        if float_value.eqb f f then int (Z.to_N (float_value.to_bits f))
        else XUnsup "the bytes of a NaN"
    | Vmember_ptr _ None => int (x_mptr_null ty)
    | Vmember_ptr cls (Some mb) => bytes (XBmptr cls mb)
    end.

  (** The bytes of a scalar object, the first byte first. *)
  Definition x_cell_bytes (c : xcell) : xres (list xbyte) :=
    match c.(xc_part) with
    | nil => x_repr c.(xc_ty) c.(xc_val)
    | bs => XOk bs
    end.

  (** The byte [b] as an integer. A byte of a pointer is the byte of its
      address. A byte of a pointer to data member is the byte of the offset of
      the member. [None]: an indeterminate byte. *)
  Definition x_byte_int (b : xbyte) : xres (option N) :=
    match b with
    | XBundef => XOk None
    | XBpad => XUnsup "the value of a padding byte"
    | XBval n => XOk (Some n)
    | XBptr p i =>
        match xaddr p with
        | Some a => XOk (Some (x_nth_byte a i))
        | None => XUnsup "a byte of a pointer without an address"
        end
    | XBmptr cls mb i =>
        match fn_quals mb , offset_of σ cls mb with
        | None , Some z => XOk (Some (x_nth_byte (Z.to_N z) i))
        | _ , _ => XUnsup "the value of a byte of a pointer to member function"
        end
    end.

  (** The value of type [ty] with the object representation [n]. A pointer
      from an address is a pointer into the live block that has this
      address. *)
  Definition x_unrepr (m : xmem) (ty : type) (n : N) : xres val :=
    match drop_qualifiers ty with
    | Tnum _ Unsigned => XOk (Vint (Z.of_N n))
    | Tnum sz Signed => XOk (Vint (to_signed (int_rank.bitsize (genv_abi σ) sz) (Z.of_N n)))
    | Tchar_ _ => XOk (Vchar n)
    | Tbool =>
        if bool_decide (n <= 1) then XOk (Vint (Z.of_N n))
        else XUnsup "an object of type bool with a representation that is not 0 or 1"
    | Tptr _ | Tnullptr =>
        if bool_decide (n = 0) then XOk (Vptr nullptr) else
        match x_bounds_of m n with
        | Some (lo, hi) =>
            if bool_decide (n <= hi)
            then XOk (Vptr (xptr lo ,, o_sub σ Tuchar (Z.of_N (n - lo))))
            else XUnsup "a pointer from bytes that are not an address of live storage"
        | None => XUnsup "a pointer from bytes that are not an address of live storage"
        end
    | Tfloat_ ft => XOk (Vfloat ft (float_value.of_bits ft (Z.of_N n)))
    | Tmember_pointer _ _ =>
        match mptr_null ty with
        | Some v =>
            if bool_decide (n = x_mptr_null ty) then XOk v
            else XUnsup "a pointer to member from bytes that are not the bytes of one"
        | None => XUnsup "a value of this type from its bytes"
        end
    | Tenum nm =>
        match drop_qualifiers <$> underlying_type (genv_tu σ) nm with
        | Some (Tnum _ Unsigned) => XOk (Vint (Z.of_N n))
        | Some (Tnum sz Signed) => XOk (Vint (to_signed (int_rank.bitsize (genv_abi σ) sz) (Z.of_N n)))
        | _ => XUnsup "a value of this enumeration type from its bytes"
        end
    | _ => XUnsup "a value of this type from its bytes"
    end.

  (** The pointer with the object representation [bs], if [bs] has each byte
      of one pointer. *)
  Definition x_whole_ptr (bs : list xbyte) : option ptr :=
    match bs with
    | XBptr p 0 :: _ =>
        if bool_decide (bs = XBptr p <$> seqN 0 (pointer_size σ)) then Some p else None
    | _ => None
    end.

  (** [x_whole_ptr] for a pointer to member of [n] bytes. *)
  Definition x_whole_mptr (n : N) (bs : list xbyte) : option val :=
    match bs with
    | XBmptr cls mb 0 :: _ =>
        if bool_decide (bs = XBmptr cls mb <$> seqN 0 n) then Some (Vmember_ptr cls (Some mb))
        else None
    | _ => None
    end.

  (** The value of type [ty] with the object representation [bs], which has
      no indeterminate byte. *)
  Definition x_of_bytes (m : xmem) (ty : type) (bs : list xbyte) : xres val :=
    match drop_qualifiers ty , bs , x_whole_ptr bs with
    | Tptr _ , _ , Some p => XOk (Vptr p)
    | Tnum int_rank.Ichar Unsigned , [(XBptr _ _ | XBmptr _ _ _ | XBpad) as b] , _ =>
        XOk (Vraw (raw_of b))
    | Tmember_pointer _ _ , XBmptr _ _ _ :: _ , _ =>
        match x_whole_mptr (x_size ty) bs with
        | Some (Vmember_ptr c mb) =>
            if bool_decide (mptr_null ty = Some (Vmember_ptr c None)) then XOk (Vmember_ptr c mb)
            else XUnsup "a pointer to member from the bytes of a pointer to a member of another class"
        | _ => XUnsup "a pointer to member from bytes that are not the bytes of one"
        end
    | _ , _ , _ =>
        n ← foldr (fun b r => r ← r;;; b ← x_byte_int b;;; XOk (default 0 b + 256 * r))
              (XOk 0) bs;;;
        x_unrepr m ty n
    end.

  (** The address [a] is in a live block, no scalar object has this byte, and
      the byte is not in the first [pointer_size] bytes of an object with a
      dynamic type. *)
  Definition x_padding (m : xmem) (a : N) : bool :=
    match x_bounds_of m a with
    | Some (lo, hi) =>
        bool_decide (a < hi) &&
        (if x_cover m a is None then true else false) &&
        forallb (fun j =>
            negb (bool_decide (lo + j <= a)) ||
            (if PM.find (xkey (a - j)) m.(xm_vt) is Some (_ :: _) then false else true))
          (seqN 0 (pointer_size σ))
    | None => false
    end.

  (** The byte at the address [a]. *)
  Definition x_get_byte (m : xmem) (a : N) : xres xbyte :=
    match x_cover m a , PM.find (xkey (blk_of a)) m.(xm_blocks) with
    | Some (a0, c) , Some _ =>
        bs ← x_cell_bytes c;;;
        XOk (default XBundef (bs !! N.to_nat (a - a0)))
    | _ , _ => if x_padding m a then XOk XBpad else x_nocell m a
    end.

  (** The [n] bytes from the address [a] are in one live block. *)
  Definition x_range (m : xmem) (a n : N) : xres unit :=
    if bool_decide (a < blk_base 1) then
      XUb "an access to bytes through a null pointer ([cstring.syn], C17 7.24.1/2)"
    else
      match x_bounds_of m a with
      | Some (_, hi) =>
          if bool_decide (a + n <= hi) then XOk tt
          else XUb "an access to bytes outside the bounds of the storage ([cstring.syn], C17 7.24.1/2)"
      | None =>
          if blk_issued m (blk_of a) then
            XUb "an access to bytes of storage that ended ([basic.stc.general]/4)"
          else XUnsup "an access to bytes of storage that is not in this translation unit"
      end.

  (** The entries of the table [t] in the block of the address [a], at [a] or
      before it. *)
  Definition x_before {A} (t : PM.t A) (a : N) : list (N * A) :=
    List.filter (fun e => bool_decide (e.1 <= a) && bool_decide (blk_of e.1 = blk_of a))
      ((fun e => (N.pos e.1 - 1, e.2)) <$> PM.elements t).

  (** An object of class type at the address [b] covers the address [a]. *)
  Definition x_covers (b : N) (ty : type) (a : N) : bool :=
    bool_decide (a < b + default 0 (size_of σ ty)).

  (** A write to a <<const>> cell at the address [a]. An assignment to another
      member of a union ends the active member, which can be <<const>> or have
      <<const>> members ([class.union.general]/6), and the address does not
      tell which member the program names. *)
  Definition x_const_write {A} (m : xmem) (a : N) : xres A :=
    if existsb (fun '(b, l) =>
         existsb (fun e => (if e.2 is XSunion _ then true else false) &&
                           x_covers b (Tnamed e.1) a) l) (x_before m.(xm_objs) a)
    then XUnsup "a write to a union whose active member is const"
    else XUb "a write to a const object ([dcl.type.cv]/4)".

  (** The memory after a write of [n] bytes from the address [dst]: [src a]
      is the new byte at the address [a]. For a scalar object that the
      write covers, [whole a0 c] can give the new value of the object at
      [a0] without its bytes. A byte without a scalar object stays as it
      is. *)
  Definition x_put_bytes (m : xmem) (dst n : N) (src : N -> xres xbyte)
      (whole : N -> xcell -> option val) : xres xmem :=
    let lo := if bool_decide (15 <= dst) then dst - 15 else 0 in
    m1 ← foldN (fun acc i =>
      m' ← acc;;;
      let a0 := lo + i in
      match PM.find (xkey a0) m.(xm_cells) with
      | None => XOk m'
      | Some c =>
          let sz := x_size c.(xc_ty) in
          if negb (bool_decide (dst < a0 + sz)) then XOk m'
          else if c.(xc_const) then x_const_write m a0
          else
            let put v := XOk (set_cells (PM.add (xkey a0) (XCell c.(xc_ty) v false)) m') in
            match (if bool_decide (dst <= a0) && bool_decide (a0 + sz <= dst + n)
                   then whole a0 c else None) with
            | Some v => put v
            | None =>
                old ← x_cell_bytes c;;;
                bytes ← foldN (fun acc j =>
                           bs ← acc;;;
                           b ← (if bool_decide (dst <= a0 + j) && bool_decide (a0 + j < dst + n)
                                then src (a0 + j)
                                else XOk (default XBundef (old !! N.to_nat j)));;;
                           XOk (bs ++ [b])%list) sz (XOk nil);;;
                if forallb (fun b => if b is XBundef then false else true) bytes then
                  v ← x_of_bytes m c.(xc_ty) bytes;;;
                  put v
                else if forallb (fun b => if b is XBundef then true else false) bytes then put Vundef
                else XOk (set_cells (PM.add (xkey a0) (XCellP c.(xc_ty) Vundef false bytes)) m')
            end
      end) (dst + n - lo) (XOk m);;;
    (* A byte of storage from an allocation function that has no object: the
       write makes an object of type <<unsigned char>> there
       ([intro.object]/10). *)
    if negb (x_heap_range m dst n) then XOk m1 else
    foldN (fun acc i =>
      m' ← acc;;;
      match x_cover m (dst + i) with
      | Some _ => XOk m'
      | None =>
          b ← src (dst + i);;;
          v ← (if b is XBundef then XOk Vundef else x_of_bytes m Tuchar [b]);;;
          XOk (set_cells (PM.add (xkey (dst + i)) (XCell Tuchar v false)) m')
      end) n (XOk m1).

  (** The types of the glvalues that can access the bytes of each object
      ([basic.lval]/11.3). *)
  Definition x_byte_type (ty : type) : bool :=
    match drop_qualifiers ty with
    | Tchar_ char_type.Cchar | Tnum int_rank.Ichar Unsigned => true
    | _ => false
    end.

  (** The value that an access at the type [ty] gives for an object with the
      value [v]. An indeterminate object of type <<unsigned char>> gives a
      raw byte, which the program can copy ([basic.indet]/2). For the other
      types the value stays [Vundef], and its use is undefined behavior. The
      memory keeps [Vundef], not the raw byte ([x_keep]). *)
  Definition x_give (ty : type) (v : val) : val :=
    match v , drop_qualifiers ty with
    | Vundef , Tnum int_rank.Ichar Unsigned => Vraw (raw_of XBundef)
    | _ , _ => v
    end.
  Definition x_keep (v : val) : val :=
    match v with
    | Vraw r => if raw_to r is XBundef then Vundef else v
    | _ => v
    end.

  Definition x_load_byte (m : xmem) (ty : type) (p : ptr) : xres val :=
    match xaddr p with
    | None => XUnsup "an access through a pointer without an address"
    | Some a =>
        b ← x_get_byte m a;;;
        if b is XBundef then XOk Vundef else x_of_bytes m ty [b]
    end.

  (** ** Scalar objects

      An access at a byte type to an object of another type, or to a byte
      of an object after its first byte, is an access to the object
      representation. *)

  (** [p] is the address of storage from an allocation function that has
      room for an object of the scalar type [ty] and has no object in these
      bytes. An access at the type [ty] then finds an object of type [ty]
      that the allocation made ([intro.object]/10, [c.malloc]): its value is
      indeterminate until the first store. *)
  Definition x_fresh (m : xmem) (ty : type) (p : ptr) : bool :=
    match xaddr p with
    | Some a =>
        x_scalar_ty ty && x_heap_range m a (x_size ty) &&
        bool_decide (a `mod` default 1 (x_align_of σ ty) = 0) &&
        forallb (fun i => if x_cover m (a + i) is None then true else false) (seqN 0 (x_size ty))
    | None => false
    end.

  (** The bytes of an object of type [ty] at [p], if <<malloc>> gave the
      storage and each byte is an object of type <<unsigned char>>, for
      example after a <<memcpy>> ([x_put_bytes]), or has no object yet.
      <<malloc>> implicitly creates an object of type [ty] there
      ([intro.object]). *)
  Definition x_heap_bytes (m : xmem) (ty : type) (p : ptr) : option (N * list xbyte) :=
    match xaddr p with
    | Some a =>
        let byte i :=
          match PM.find (xkey (a + i)) m.(xm_cells) with
          | Some c =>
              if bool_decide (c.(xc_ty) = Tuchar) && negb c.(xc_const)
              then match x_cell_bytes c with XOk [b] => Some b | _ => None end
              else None
          | None => if x_cover m (a + i) is None then Some XBundef else None
          end in
        if x_scalar_ty ty && x_heap_range m a (x_size ty) &&
           bool_decide (a `mod` default 1 (x_align_of σ ty) = 0)
        then (fun bs => (a, bs)) <$> mapM byte (seqN 0 (x_size ty))
        else None
    | None => None
    end.

  Definition x_load (m : xmem) (ty : type) (p : ptr) : xres val :=
    xmap (x_give ty)
    match x_cell m p with
    | XOk (_, c) =>
        (* An object with some indeterminate bytes: a byte type reads its
           byte, and the value at the type of the object is indeterminate. *)
        if (if c.(xc_part) is nil then false else true) &&
           negb (bool_decide (erase_qualifiers c.(xc_ty) = erase_qualifiers ty)) &&
           x_byte_type ty
        then x_load_byte m ty p else
        match x_view c.(xc_ty) ty c.(xc_val) with
        | XOk v => XOk v
        | e =>
            if x_byte_type ty then x_load_byte m ty p else
            match x_heap_bytes m ty p with
            | Some (_, bs) =>
                if forallb (fun b => if b is XBundef then false else true) bs
                then x_of_bytes m (erase_qualifiers ty) bs else XOk Vundef
            | None => e
            end
        end
    | XUb w => XUb w
    | XUnsup w =>
        if x_fresh m ty p then XOk (match xaddr p with Some a => x_new_val m a ty | None => Vundef end)
        else if x_byte_type ty then x_load_byte m ty p else
        (* some bytes have an object, and the first one has none *)
        if x_heap_bytes m ty p is Some _ then XOk Vundef else XUnsup w
    end.

  Definition x_store_byte (m : xmem) (ty : type) (p : ptr) (v : val) : xres xmem :=
    match xaddr p with
    | None => XUnsup "an access through a pointer without an address"
    | Some a =>
        match x_cover m a with
        | Some _ =>
            x_put_bytes m a 1 (fun _ => xmap (hd XBundef) (x_repr ty v)) (fun _ _ => None)
        | None => if x_padding m a then XOk m else x_nocell m a
        end
    end.

  (** The store of an object of type [ty] at [a] over the objects of its
      bytes ([x_heap_bytes]). *)
  Definition x_store_heap (m : xmem) (ty : type) (cst : bool) (a : N) (v : val) : xres xmem :=
    let cells := foldN (fun cs i => PM.remove (xkey (a + i)) cs) (x_size ty) m.(xm_cells) in
    XOk (set_cells (fun _ => PM.add (xkey a) (XCell (erase_qualifiers ty) v cst) cells) m).

  Definition x_store (m : xmem) (ty : type) (cst : bool) (p : ptr) (v : val) : xres xmem :=
    let v := x_keep v in
    match x_cell m p with
    | XOk (a, c) =>
        if c.(xc_const) then x_const_write m a else
        (* A write of one byte into a larger object keeps the other bytes. *)
        if x_byte_type ty && negb (bool_decide (x_size c.(xc_ty) = 1)) then x_store_byte m ty p v else
        match x_view ty c.(xc_ty) v with
        | XOk v' => XOk (set_cells (PM.add (xkey a) (XCell c.(xc_ty) v' cst)) m)
        | e =>
            if x_byte_type ty then x_store_byte m ty p v else
            match x_heap_bytes m ty p with
            | Some _ => x_store_heap m ty cst a v
            | None => _ ← e;;; XOk m
            end
        end
    | XUb w => XUb w
    | XUnsup w =>
        match xaddr p with
        | Some a =>
            if x_fresh m ty p
            then XOk (set_cells (PM.add (xkey a) (XCell (erase_qualifiers ty) v cst)) m)
            else if x_byte_type ty then x_store_byte m ty p v else
            if x_heap_bytes m ty p is Some _ then x_store_heap m ty cst a v else XUnsup w
        | None => XUnsup w
        end
    end.

  Definition x_new_block (m : xmem) (sz : N) (k : xkind) : N * xmem :=
    let '(XNext up low down) := m.(xm_next) in
    let '(n, nx) := if down then (low, XNext up (N.pred low) down)
                    else (up, XNext (N.succ up) low down) in
    (blk_base n, set_next (fun _ => nx) (set_blocks (PM.add (xkey n) (sz, k)) m)).

  Definition x_alloc (m : xmem) (ty : type) : xres (ptr * xmem) :=
    let '(a, m) := x_new_block m (x_size ty) XKscalar in
    XOk (xptr a, set_cells (PM.add (xkey a) (XCell ty Vundef false)) m).

  (** The end of the block of the address [a], if [a] is its base and the
      block has the kind [k]. The end of an object that a delete-expression
      destroys does not end the block. *)
  Definition x_end_block (k : xkind) (a : N) (m : xmem) : xmem :=
    if bool_decide (a = blk_base (blk_of a)) &&
       negb (bool_decide (Tvoid ∈ new_at m a)) then
      match PM.find (xkey (blk_of a)) m.(xm_blocks) with
      | Some (_, k') =>
          if bool_decide (k' = k) then set_blocks (PM.remove (xkey (blk_of a))) m else m
      | None => m
      end
    else m.

  (** The end of the storage of a complete object whose initialization an
      exception stopped. The block ends, with each object in it: a later
      access finds no block. No effect if [p] is not the start of a live
      block (the storage of the object ended before, or it is part of
      another object). *)
  Definition x_abandon (m : xmem) (p : ptr) : xres xmem :=
    match xaddr p with
    | None => XUnsup "the end of an object without an address"
    | Some a =>
        if bool_decide (a = blk_base (blk_of a))
        then XOk (set_blocks (PM.remove (xkey (blk_of a))) m) else XOk m
    end.

  Definition x_free (m : xmem) (ty : type) (p : ptr) : xres xmem :=
    a ← (match x_cell m p with
         | XOk (a, _) => XOk a
         | XUb w => XUb w
         | XUnsup w =>
             (* The block is live. For example, a placement new-expression put an
                object in an array of bytes: [x_clear] removed the bytes. *)
             match xaddr p with
             | Some a =>
                 if (if x_bounds_of m a is Some (_, hi) then bool_decide (a < hi) else false)
                 then XOk a else XUnsup w
             | None => XUnsup w
             end
         end);;;
    let m := set_cells (PM.remove (xkey a)) m in
    XOk (x_end_block XKarray a (x_end_block XKscalar a m)).

  Definition x_retag (m : xmem) (ty : type) (b b' : bool) (p : ptr) : xres xmem :=
    '(a, c) ← x_cell m p;;;
    XOk (set_cells (PM.add (xkey a) (XCellP c.(xc_ty) c.(xc_val) b' c.(xc_part))) m).

  (** ** Arrays of scalar objects *)

  Definition x_alloc_array (m : xmem) (ty : type) (n : N) : xres (ptr * xmem) :=
    match size_of σ ty with
    | Some sz =>
        let '(a, m) := x_new_block m (N.max 1 (n * sz)) XKarray in
        XOk (xptr a, set_arrays (PM.add (xkey a) (ty, n)) m)
    | None => XUnsup "an array of elements without a size"
    end.

  (** Uninitialized storage for an object of type [ty] at the address [a]: a
      scalar object, storage that the machine keeps for an object of class
      type, or an array that the machine keeps. *)
  Definition x_place (m0 : xmem) (ty : type) (a : N) (m : xmem) : xmem :=
    match scalar_type ty with
    | Some (sty, _) => set_cells (PM.add (xkey a) (XCell sty (x_new_val m0 a sty) false)) m
    | None =>
        match drop_qualifiers ty with
        | Tnamed cls => set_objs (pm_set a cls XSkept) m
        | Tarray ety n => set_arrays (PM.add (xkey a) (erase_qualifiers ety, n)) m
        | Tref _ | Trv_ref _ => set_cells (PM.add (xkey a) (XCell (erase_qualifiers ty) Vundef false)) m
        | _ => m
        end
    end.

  Definition x_claim_array (m : xmem) (ty : type) (n : N) (p : ptr) : xres xmem :=
    match xaddr p , size_of σ ty with
    | Some a , Some sz =>
        match PM.find (xkey a) m.(xm_arrays) with
        | Some (_, n') =>
            if bool_decide (n' = n) then
              let m1 := set_arrays (PM.remove (xkey a)) m in
              XOk (foldN (fun m' i => x_place m ty (a + i * sz) m') n m1)
            else XUnsup "the storage is not an array of that length that the machine keeps"
        | None => XUnsup "the storage is not an array that the machine keeps"
        end
    | _ , _ => XUnsup "an array at a pointer without an address"
    end.

  (** ** Objects of class type *)

  Definition x_cls (ty : type) : xres globname :=
    match drop_qualifiers ty with
    | Tnamed cls => XOk cls
    | _ => XUnsup "storage for a type that is not a class"
    end.

  Definition x_alloc_obj (m : xmem) (ty : type) : xres (ptr * xmem) :=
    cls ← x_cls ty;;;
    match size_of σ ty with
    | Some sz =>
        let '(a, m) := x_new_block m (N.max 1 sz) XKobj in
        XOk (xptr a, set_objs (pm_set a cls XSkept) m)
    | None => XUnsup "an object of a class without a size"
    end.

  Definition x_obj (m : xmem) (ty : type) (p : ptr) : xres (N * globname * xstate) :=
    cls ← x_cls ty;;;
    match xaddr p with
    | Some a =>
        match pm_get a cls m.(xm_objs) , PM.find (xkey (blk_of a)) m.(xm_blocks) with
        | Some st , Some _ => XOk (a, cls, st)
        | Some _ , None =>
            XUb "an object of class type after the end of its storage ([basic.stc.general]/4)"
        | None , _ => XUnsup "the machine has no storage for an object of this class at this address"
        end
    | None => XUnsup "an object at a pointer without an address"
    end.

  Definition x_check_obj (m : xmem) (ty : type) (p : ptr) : xres unit :=
    '(a, cls, st) ← x_obj m ty p;;;
    match st with
    | XSkept => XOk tt
    | _ => XUnsup "the machine does not keep the storage of this object"
    end.

  Definition x_claim_obj (m : xmem) (ty : type) (p : ptr) : xres xmem :=
    '(a, cls, st) ← x_obj m ty p;;;
    match st with
    | XSkept => XOk (set_objs (pm_set a cls XSowned) m)
    | _ => XUnsup "the machine does not keep the storage of this object"
    end.

  Definition x_free_obj (m : xmem) (ty : type) (p : ptr) : xres xmem :=
    '(a, cls, st) ← x_obj m ty p;;;
    XOk (x_end_block XKarray a (x_end_block XKobj a (set_objs (pm_del a cls) m))).

  (** The fields and the bases of an object of the class [cls] at [p], with
      their addresses and types. *)
  Definition x_parts (cls : globname) (p : ptr) : xres (list (N * type)) :=
    match (genv_tu σ).(types) !! cls ≫= nv_struct_of with
    | Some st =>
        if negb (struct_ok_c st) then
          XUnsup "a class that the machine does not support ([struct_ok_c])"
        else
          let flds := omap (fun m => (fun a => (a, m.(mem_type)))
                                       <$> xaddr (p ,, o_field σ (Field cls m.(mem_name))))
                        st.(s_fields) in
          let bases := omap (fun b => (fun a => (a, Tnamed b.1)) <$> xaddr (p ,, o_base σ cls b.1))
                         st.(s_bases) in
          if bool_decide (length flds = length st.(s_fields)) &&
             bool_decide (length bases = length st.(s_bases))
          then XOk (flds ++ bases)%list
          else XUnsup "a field or a base without an address"
    | None => XUnsup "a class that is not a struct with a definition"
    end.

  (** The end of the storage of an object of type [ty] at the address [a]
      ([x_place]): its scalar objects, the storage of its class objects, and
      the arrays, with their elements. *)
  Fixpoint x_unplace (ty : type) (a : N) (m : xmem) : xmem :=
    match scalar_type ty with
    | Some _ => set_cells (PM.remove (xkey a)) m
    | None =>
        match ty with
        | Tnamed cls => set_objs (pm_del a cls) m
        | Tarray ety n =>
            let sz := default 1 (size_of σ ety) in
            foldN (fun m' i => x_unplace ety (a + i * sz) m') n (set_arrays (PM.remove (xkey a)) m)
        | Tref _ | Trv_ref _ => set_cells (PM.remove (xkey a)) m
        | _ => m
        end
    end.

  Definition x_open_struct (m : xmem) (cls : globname) (p : ptr) : xres xmem :=
    '(a, _, st) ← x_obj m (Tnamed cls) p;;;
    parts ← x_parts cls p;;;
    let m1 := set_objs (pm_set a cls XSopen) m in
    XOk (foldl (fun m' '(a, ty) => x_place m ty a m') m1 parts).

  Definition x_close_struct (m : xmem) (cls : globname) (p : ptr) : xres xmem :=
    '(a, _, st) ← x_obj m (Tnamed cls) p;;;
    parts ← x_parts cls p;;;
    let m1 := foldl (fun m' '(a, ty) => x_unplace ty a m') m parts in
    XOk (set_objs (pm_set a cls XSowned) m1).

  (** ** Unions *)

  Definition x_union (cls : globname) : xres decl.Union :=
    match (genv_tu σ).(types) !! cls with
    | Some (Gunion u) => XOk u
    | _ => XUnsup "a class that is not a union with a definition"
    end.

  (** The address and the type of the member number [i] of the union [cls]
      at [p]. *)
  Definition x_member (cls : globname) (u : decl.Union) (i : nat) (p : ptr) : xres (N * type) :=
    match u.(u_fields) !! i with
    | Some mb =>
        match xaddr (p ,, o_field σ (Field cls mb.(mem_name))) with
        | Some a => XOk (a, mb.(mem_type))
        | None => XUnsup "a member of a union without an address"
        end
    | None => XUnsup "a union without a member of this number"
    end.

  (** [mem_open_union]. *)
  Definition x_open_union (m : xmem) (cls : globname) (oi : option nat) (p : ptr) : xres xmem :=
    '(a, _, _) ← x_obj m (Tnamed cls) p;;;
    u ← x_union cls;;;
    let m1 := set_objs (pm_set a cls (XSunion oi)) m in
    match oi with
    | Some i => '(am, ty) ← x_member cls u i p;;; XOk (x_place m ty am m1)
    | None => XOk m1
    end.

  (** The end of the object of type [ty] at the address [a], with its
      subobjects: the fields and the bases of an object of class type, the
      active member of a union, the elements of an array. [fuel] is a bound
      for the depth of the subobjects. *)
  Fixpoint x_drop (fuel : nat) (ty : type) (a : N) (m : xmem) : xmem :=
    match fuel with
    | O => m
    | S fuel =>
        match scalar_type ty with
        | Some _ => set_cells (PM.remove (xkey a)) m
        | None =>
            match drop_qualifiers ty with
            | Tnamed cls =>
                let m1 := set_objs (pm_del a cls) m in
                match pm_get a cls m.(xm_objs) , (genv_tu σ).(types) !! cls with
                | Some XSopen , Some (Gstruct _) =>
                    match x_parts cls (xptr a) with
                    | XOk parts => foldl (fun m' '(a', ty') => x_drop fuel ty' a' m') m1 parts
                    | _ => m1
                    end
                | Some (XSunion (Some i)) , Some (Gunion u) =>
                    match x_member cls u i (xptr a) with
                    | XOk (a', ty') => x_drop fuel ty' a' m1
                    | _ => m1
                    end
                | _ , _ => m1
                end
            | Tarray ety n =>
                let sz := default 1 (size_of σ ety) in
                foldN (fun m' i => x_drop fuel ety (a + i * sz) m') n
                  (set_arrays (PM.remove (xkey a)) m)
            | _ => m
            end
        end
    end.

  (** The object of type [ty] at the address [d] of [m] becomes a copy of
      the object at the address [s] of [m0], with its subobjects. A scalar
      object of the copy is <<const>> if its type is. *)
  Fixpoint x_dup (fuel : nat) (ty : type) (s d : N) (m0 m : xmem) : xres xmem :=
    match fuel with
    | O => XUnsup "runner: the copy of an object with too many levels of subobjects"
    | S fuel =>
        match scalar_type ty with
        | Some (sty, c) =>
            match PM.find (xkey s) m0.(xm_cells) with
            | Some cell =>
                v ← x_view cell.(xc_ty) sty cell.(xc_val);;;
                XOk (set_cells (PM.add (xkey d) (XCellP sty v c cell.(xc_part))) m)
            | None => XUnsup "the copy of an object without a value in the machine"
            end
        | None =>
            match drop_qualifiers ty with
            | Tnamed cls =>
                match pm_get s cls m0.(xm_objs) , (genv_tu σ).(types) !! cls with
                | Some XSopen , Some (Gstruct _) =>
                    ps ← x_parts cls (xptr s);;;
                    pd ← x_parts cls (xptr d);;;
                    foldl (fun acc sd => m' ← acc;;; x_dup fuel sd.1.2 sd.1.1 sd.2.1 m0 m')
                      (XOk (set_objs (pm_set d cls XSopen) m)) (combine ps pd)
                | Some (XSunion oi) , Some (Gunion u) =>
                    let m1 := set_objs (pm_set d cls (XSunion oi)) m in
                    match oi with
                    | Some i =>
                        '(s', ty') ← x_member cls u i (xptr s);;;
                        '(d', _) ← x_member cls u i (xptr d);;;
                        x_dup fuel ty' s' d' m0 m1
                    | None => XOk m1
                    end
                | Some st , _ => XOk (set_objs (pm_set d cls st) m)
                | None , _ => XUnsup "the copy of an object of class type that the machine does not have"
                end
            | Tarray ety n =>
                let sz := default 1 (size_of σ ety) in
                match PM.find (xkey s) m0.(xm_arrays) with
                | Some e => XOk (set_arrays (PM.add (xkey d) e) m)
                | None =>
                    foldN (fun acc i => m' ← acc;;; x_dup fuel ety (s + i * sz) (d + i * sz) m0 m')
                      n (XOk m)
                end
            | _ => XUnsup "the copy of an object of this type"
            end
        end
    end.

  (** [mem_close_union]. *)
  Definition x_close_union (m : xmem) (cls : globname) (p : ptr) : xres xmem :=
    '(a, _, st) ← x_obj m (Tnamed cls) p;;;
    match st with
    | XSunion oi =>
        u ← x_union cls;;;
        m1 ← match oi with
             | Some i => '(ai, ty) ← x_member cls u i p;;; XOk (x_drop 64 ty ai m)
             | None => XOk m
             end;;;
        XOk (set_objs (pm_set a cls XSowned) m1)
    | _ => XUnsup "the end of a union object that the machine does not have"
    end.

  (** [mem_union_active]. *)
  Definition x_union_active (m : xmem) (cls : globname) (p : ptr) : xres (option nat) :=
    '(_, _, st) ← x_obj m (Tnamed cls) p;;;
    match st with
    | XSunion oi => XOk oi
    | _ => XUnsup "a union object that the machine does not have"
    end.

  (** [mem_keep_obj]: the subobjects of the object end, and the machine keeps
      its storage. *)
  Definition x_keep_obj (m : xmem) (ty : type) (p : ptr) : xres xmem :=
    '(a, cls, _) ← x_obj m ty p;;;
    XOk (set_objs (pm_set a cls XSkept) (x_drop 64 (Tnamed cls) a m)).

  (** [mem_copy_union]. A copy to the same object has no effect
      ([wp_union_self_copy]). The old active member of the destination
      ends; if it is a <<const>> scalar object, the copy is a write to a
      <<const>> object. *)
  Definition x_copy_union (m : xmem) (cls : globname) (src dst : ptr) : xres xmem :=
    '(s, _, st) ← x_obj m (Tnamed cls) src;;;
    '(d, _, dst_st) ← x_obj m (Tnamed cls) dst;;;
    if bool_decide (s = d) then XOk m else
    match st with
    | XSunion oi =>
        u ← x_union cls;;;
        m1 ← match dst_st with
             | XSunion (Some j) =>
                 '(dj, tyj) ← x_member cls u j dst;;;
                 match PM.find (xkey dj) m.(xm_cells) with
                 | Some cell =>
                     if cell.(xc_const) then XUb "a write to a const object ([dcl.type.cv]/4)"
                     else XOk (x_drop 64 tyj dj m)
                 | None => XOk (x_drop 64 tyj dj m)
                 end
             | _ => XOk m
             end;;;
        let m2 := set_objs (pm_set d cls (XSunion oi)) m1 in
        match oi with
        | Some i =>
            '(si, ty) ← x_member cls u i src;;;
            '(di, _) ← x_member cls u i dst;;;
            x_dup 64 ty si di m m2
        | None => XOk m2
        end
    | _ => XUnsup "the copy of a union object that the machine does not have"
    end.

  (** ** Storage from allocation functions, and new objects *)

  Definition x_alloc_storage (m : xmem) (k : alloc_kind) (n : N) : xres (ptr * xmem) :=
    (* A block has fewer than 2^32 addresses. *)
    if bool_decide (2 ^ 32 <= n) then XUnsup "an allocation of 4 GiB or more" else
    let '(a, m) := x_new_block m n (XKheap k) in
    XOk (xptr a, m).

  Definition x_free_storage (m : xmem) (k : alloc_kind) (osz : option N) (p : ptr) : xres xmem :=
    match xaddr p with
    | None => XUnsup "a deallocation at a pointer without an address"
    | Some a =>
        match PM.find (xkey (blk_of a)) m.(xm_blocks) with
        | Some (sz, XKheap k') =>
            if negb (bool_decide (a = blk_base (blk_of a))) then
              XUb "a deallocation of a pointer that is not the start of the storage ([basic.stc.dynamic.deallocation]/3)"
            (* Storage from <<operator new[]>> can go to <<operator delete>>:
               the default <<operator new[]>> gives the result of
               <<operator new>> ([new.delete.array]/4). *)
            else if negb (bool_decide (k' = k) ||
                          (bool_decide (k' = AKnew_array) && bool_decide (k = AKnew))) then
              XUb "a deallocation function that is not of the family of the allocation function ([new.delete.single]/11, [new.delete.array]/11)"
            else if negb (bool_decide (default sz osz = sz)) then
              XUb "a sized deallocation with a size that is not the size of the allocation ([new.delete.single]/11)"
            else XOk (set_blocks (PM.remove (xkey (blk_of a))) m)
        | Some _ =>
            XUb "a deallocation of storage that is not from an allocation function ([basic.stc.dynamic.deallocation]/3)"
        | None =>
            if blk_issued m (blk_of a) then
              XUb "a deallocation of storage that ended (a second deallocation, [basic.stc.dynamic.deallocation]/3)"
            else XUnsup "a deallocation of storage that is not in this translation unit"
        end
    end.

  (** The end of the objects in the [n] bytes from the address [a], whose
      storage a new object reuses ([basic.life]/2): the scalar objects, the
      arrays that the machine keeps, and the dynamic types. *)
  Definition x_clear (m : xmem) (a n : N) : xmem :=
    let lo := if bool_decide (15 <= a) then a - 15 else 0 in
    let hits (b : N) (c : xcell) := bool_decide (b < a + n) && bool_decide (a < b + x_size c.(xc_ty)) in
    if bool_decide (n <= 4096) then
      foldN (fun m' i =>
        let b := lo + i in
        let m' := match PM.find (xkey b) m.(xm_cells) with
                  | Some c => if hits b c then set_cells (PM.remove (xkey b)) m' else m'
                  | None => m'
                  end in
        if bool_decide (b < a) then m'
        else set_arrays (PM.remove (xkey b)) (set_vt (PM.remove (xkey b)) m')) (a + n - lo) m
    else
      let keep {A} (t : PM.t A) : PM.t A :=
        PM.fold (fun k x t => if bool_decide (a <= N.pos k - 1) && bool_decide (N.pos k - 1 < a + n)
                              then PM.remove k t else t) t t in
      set_cells (fun t => PM.fold (fun k c t => if hits (N.pos k - 1) c then PM.remove k t else t) t t)
        (set_arrays keep (set_vt keep m)).

  (** A new object of type [ty] at the address [a] that is a member of a union
      object: it is the active member now ([class.union.general]/6), and the
      old active member ends. *)
  Definition x_new_member (m : xmem) (a : N) (ty : type) : xmem :=
    foldl (fun m' '(k, l) =>
        let b := N.pos k - 1 in
        if negb (bool_decide (blk_of b = blk_of a) && bool_decide (b <= a)) then m' else
        foldl (fun m' '(cls, st) =>
            match st , (genv_tu σ).(types) !! cls with
            | XSunion oi , Some (Gunion u) =>
                let is_new (i : nat) :=
                  match x_member cls u i (xptr b) with
                  | XOk (a', ty') =>
                      bool_decide (a' = a) && bool_decide (erase_qualifiers ty' = erase_qualifiers ty)
                  | _ => false
                  end in
                match List.find is_new (seq 0 (length u.(u_fields))) with
                | Some i =>
                    if bool_decide (oi = Some i) then m' else
                    let m' := match oi with
                              | Some j => match x_member cls u j (xptr b) with
                                          | XOk (aj, tyj) => x_drop 64 tyj aj m'
                                          | _ => m'
                                          end
                              | None => m'
                              end in
                    set_objs (pm_set b cls (XSunion (Some i))) m'
                | None => m'
                end
            | _ , _ => m'
            end) m' l)
      m (PM.elements m.(xm_objs)).

  (** The address [a] is that of a <<const>> scalar object that is a complete
      object or an element of an array ([basic.life]/10), in storage that is
      not from an allocation function. A <<const>> member of an object of
      class type is not such an object, and neither is an object of a
      placement new-expression. The memory does not know if an object of class
      type is <<const>>. *)
  Definition x_const_complete (m : xmem) (a : N) : bool :=
    match PM.find (xkey a) m.(xm_cells) , PM.find (xkey (blk_of a)) m.(xm_blocks) with
    | Some c , Some (_, (XKscalar | XKarray)) =>
        c.(xc_const) &&
        negb (existsb (fun '(b, l) => existsb (fun t => x_covers b (new_type t) a) l) (x_before m.(xm_new) a)) &&
        negb (existsb (fun '(b, l) => existsb (fun e => x_covers b (Tnamed e.1) a) l)
                (x_before m.(xm_objs) a))
    | _ , _ => false
    end.

  (** [mem_new_obj]: an uninitialized scalar object, or kept storage for an
      object of class type, at the address of the storage [ps], and the
      record of the new object. The new pointer is [ps]: the memory finds
      objects by address. *)
  Definition x_new_obj (m : xmem) (ty : type) (ps : ptr) : xres (ptr * xmem) :=
    match xaddr ps with
    | None => XUnsup "a new object at a pointer without an address"
    | Some a =>
        match x_bounds_of m a with
        | Some (lo, hi) =>
            let sz := match drop_qualifiers ty with
                      | Tarray _ _ => default 0 (size_of σ ty)
                      | _ => x_size ty
                      end in
            if negb (bool_decide (a + sz <= hi)) then
              XUb "a new object that does not fit in its storage ([expr.new]/15)"
            else if negb (bool_decide (a `mod` default 1 (x_align_of σ ty) = 0)) then
              XUb "a new object at an address without the alignment of its type ([basic.align]/1)"
            else if x_const_complete m a then
              XUb "a new object in the storage of a const object ([basic.life]/10)"
            else
              let m := x_clear (x_new_member m a ty) a sz in
              let m := new_set a (ty :: List.filter (fun t => negb (bool_decide (t = ty))) (new_at m a)) m in
              match scalar_type ty with
              | Some (sty, _) => XOk (ps, set_cells (PM.add (xkey a) (XCell sty Vundef false)) m)
              | None =>
                  match drop_qualifiers ty with
                  | Tnamed cls => XOk (ps, set_objs (pm_set a cls XSkept) m)
                  (* An array that the machine keeps ([Aclaim_array]). *)
                  | Tarray ety n =>
                      XOk (ps, set_arrays (PM.add (xkey a) (erase_qualifiers ety, n)) m)
                  | _ => XUnsup "a new object of a type that is not a scalar type, a class or an array"
                  end
              end
        | None =>
            if blk_issued m (blk_of a) then
              XUb "a new object in storage that ended ([basic.stc.general]/4)"
            else XUnsup "a new object in storage that this translation unit does not define"
        end
    end.

  (** The non-virtual base class subobjects of class [target] of an object
      of class [cls] at [p], and the object itself. *)
  Fixpoint x_base_ptrs (fuel : nat) (cls target : globname) (p : ptr) : list ptr :=
    if bool_decide (cls = target) then [p] else
    match fuel with
    | O => nil
    | S fuel =>
        match (genv_tu σ).(types) !! cls ≫= nv_struct_of with
        | Some st =>
            flat_map (fun b => x_base_ptrs fuel b.1 target (p ,, o_base σ cls b.1)) st.(s_bases)
        | None => nil
        end
    end.

  (** The new object whose base class subobject of class [cls] is at the
      address [a]: its address and its type. The object is in the same
      block. *)
  Definition x_new_with_base (m : xmem) (cls : globname) (a : N) : option (N * type) :=
    List.find (fun '(b, ty) =>
        bool_decide (blk_of b = blk_of a) &&
        match drop_qualifiers ty with
        | Tnamed d =>
            existsb (fun q => bool_decide (xaddr q = Some a)) (x_base_ptrs 64 d cls (xptr b))
        | _ => false
        end)
      (flat_map (fun '(k, tys) => (fun ty => (N.pos k - 1, ty)%N) <$> tys) (PM.elements m.(xm_new))).

  (** [mem_end_new]. *)
  Definition x_end_new (m : xmem) (md : end_new_mode) (ty : type) (p : ptr)
      : xres (ptr * xmem) :=
    match xaddr p with
    | None => XUnsup "a delete-expression at a pointer without an address"
    | Some a =>
        let at_ (a : N) (ty : type) :=
          match new_at m a , PM.find (xkey (blk_of a)) m.(xm_blocks) with
          | (_ :: _) as l , Some (_, k) =>
              let same t := bool_decide (forget_align (erase_qualifiers t) = forget_align (erase_qualifiers ty)) in
              let others := List.filter (fun t => negb (same t)) l in
              if existsb same l
              then XOk (xptr a,
                        if md is ENbase then m
                        else new_set a (if md is ENplaced then Tref ty :: others
                                        else if k is XKheap _ then others
                                        else Tvoid :: others) m)
              else XUb "a delete-expression for an object that a new-expression created with another type ([expr.delete]/3)"
          | _ , _ =>
              XUb "a delete-expression for a pointer that is not the result of a new-expression ([expr.delete]/2)"
          end in
        match md , drop_qualifiers ty with
        | ENbase , Tnamed cls =>
            match x_new_with_base m cls a with
            | Some (b, ty') => at_ b ty'
            | None => at_ a ty
            end
        | _ , _ => at_ a ty
        end
    end.

  (** [mem_new_array]. *)
  Definition x_new_array (m : xmem) (ety : type) (p : ptr) : xres N :=
    match xaddr p with
    | None => XUnsup "a delete-expression at a pointer without an address"
    | Some a =>
        match new_at m a , PM.find (xkey (blk_of a)) m.(xm_blocks) with
        | (_ :: _) as l , Some _ =>
            let len t := match drop_qualifiers t with
                         | Tarray ety' n =>
                             if bool_decide (forget_align (erase_qualifiers ety') = forget_align (erase_qualifiers ety)) then Some n
                             else None
                         | _ => None
                         end in
            match omap len l with
            | n :: _ => XOk n
            | nil =>
                if existsb (fun t => if drop_qualifiers t is Tarray _ _ then true else false) l
                then XUb "a delete-expression for an array that a new-expression created with another element type ([expr.delete]/3)"
                else XUb "a delete-expression for an array, for an object that is not an array ([expr.delete]/2)"
            end
        | _ , _ =>
            XUb "a delete-expression for a pointer that is not the result of a new-expression ([expr.delete]/2)"
        end
    end.

  (** ** The functions of the C library on bytes ([mem_fn_run]) *)

  Definition x_arg_addr (v : val) : xres N :=
    match v with
    | Vptr p =>
        match xaddr p with
        | Some a => XOk a
        | None => XUnsup "a pointer argument without an address"
        end
    | _ => XUnsup "an argument that is not a pointer"
    end.

  Definition x_arg_n (v : val) : xres N :=
    match v with
    | Vint z => if bool_decide (0 <= z)%Z then XOk (Z.to_N z) else XUnsup "a negative size argument"
    | _ => XUnsup "an argument that is not an integer"
    end.

  (** The [n] bytes from the address [a] have the dynamic type of an
      object (the bytes of a pointer to a virtual table in the C++
      implementation). *)
  Definition x_vt_in (m : xmem) (a n : N) : bool :=
    foldN (fun r i => r || (if PM.find (xkey (a + i)) m.(xm_vt) is Some (_ :: _) then true else false))
      n false.

  (** <<memcpy>> and <<memmove>>: a scalar object of the destination that
      the source has at the same place with the same type gets the value
      of that object; the other bytes go through the object
      representation. The dynamic type of an object of the source goes to
      the same place of the destination: the object representation of an
      object of a class with virtual functions has it (in the C++
      implementation, a pointer to a virtual table). A copy with the same
      source and destination has no effect: Clang makes this call for the
      assignment of an array member in a defaulted assignment operator. *)
  Definition x_memcpy (m : xmem) (move : bool) (d s n : N) : xres xmem :=
    if bool_decide (n = 0) then XOk m else
    _ ← x_range m d n;;;
    _ ← x_range m s n;;;
    if bool_decide (s = d) then XOk m
    else if negb move && bool_decide (s < d + n) && bool_decide (d < s + n) then
      XUb "a memcpy between objects that overlap ([cstring.syn], C17 7.24.2.1/2)"
    else
      m1 ← x_put_bytes m d n (fun a => x_get_byte m (a - d + s))
             (fun a0 c =>
                match PM.find (xkey (a0 - d + s)) m.(xm_cells) with
                | Some c' =>
                    if bool_decide (erase_qualifiers c'.(xc_ty) = erase_qualifiers c.(xc_ty)) &&
                       (if c'.(xc_part) is nil then true else false)
                    then Some c'.(xc_val) else None
                | None => None
                end);;;
      foldN (fun acc i =>
        m' ← acc;;;
        match PM.find (xkey (s + i)) m.(xm_vt) , PM.find (xkey (d + i)) m.(xm_vt) with
        | Some (e :: es) , _ => XOk (set_vt (PM.add (xkey (d + i)) (e :: es)) m')
        | _ , Some (_ :: _) =>
            XUnsup "a write to the bytes that hold the dynamic type of an object"
        | _ , _ => XOk m'
        end) n (XOk m1).

  Definition x_known_byte (m : xmem) (a : N) : xres N :=
    b ← x_get_byte m a;;;
    b ← x_byte_int b;;;
    match b with
    | Some x => XOk x
    | None => XUb "the use of an indeterminate value ([basic.indet]/2)"
    end.

  (** The first difference of the bytes at [a] and at [b], among at most
      [n] bytes; with [str], the comparison stops after a zero byte. *)
  Definition x_compare (m : xmem) (str : bool) (a b n : N) : xres Z :=
    r ← foldN (fun acc i =>
           r ← acc;;;
           match r with
           | Some _ => XOk r
           | None =>
               x ← x_known_byte m (a + i);;;
               y ← x_known_byte m (b + i);;;
               if negb (bool_decide (x = y)) then XOk (Some (Z.of_N x - Z.of_N y)%Z)
               else if str && bool_decide (x = 0) then XOk (Some 0%Z)
               else XOk None
           end) n (XOk None);;;
    XOk (default 0%Z r).

  (** The number of bytes from [a] to the end of its block: a bound for the
      length of a string. *)
  Definition x_rest (m : xmem) (a : N) : N :=
    match x_bounds_of m a with
    | Some (_, hi) => hi - a + 1
    | None => 1
    end.

  (** The place of the first byte [c] among the [n] bytes at [a]; with
      [str], the search has no bound. *)
  Definition x_find_byte (m : xmem) (a c n : N) : xres (option N) :=
    foldN (fun acc i =>
      r ← acc;;;
      match r with
      | Some _ => XOk r
      | None => x ← x_known_byte m (a + i);;; XOk (if bool_decide (x = c) then Some i else None)
      end) n (XOk None).

  Definition x_mem_fn (m : xmem) (f : mem_fn) (vs : list val) : xres (val * xmem) :=
    match f , vs with
    | (MFmemcpy | MFmemmove) , [vd; vs'; vn] =>
        d ← x_arg_addr vd;;; s ← x_arg_addr vs';;; n ← x_arg_n vn;;;
        m' ← x_memcpy m (bool_decide (f = MFmemmove)) d s n;;;
        XOk (vd, m')
    | MFmemset , [vd; Vint c; vn] =>
        d ← x_arg_addr vd;;; n ← x_arg_n vn;;;
        if bool_decide (n = 0) then XOk (vd, m) else
        _ ← x_range m d n;;;
        if x_vt_in m d n then
          XUnsup "a write to the bytes that hold the dynamic type of an object"
        else
        m' ← x_put_bytes m d n (fun _ => XOk (XBval (Z.to_N (c `mod` 256)))) (fun _ _ => None);;;
        XOk (vd, m')
    | MFmemcmp , [va; vb; vn] =>
        a ← x_arg_addr va;;; b ← x_arg_addr vb;;; n ← x_arg_n vn;;;
        if bool_decide (n = 0) then XOk (Vint 0, m) else
        _ ← x_range m a n;;;
        _ ← x_range m b n;;;
        r ← x_compare m false a b n;;;
        XOk (Vint r, m)
    | MFmemchr , [Vptr p; Vint c; vn] =>
        a ← x_arg_addr (Vptr p);;; n ← x_arg_n vn;;;
        (* The byte after the block ends the search ([x_nocell]). *)
        r ← x_find_byte m a (Z.to_N (c `mod` 256)) (N.min n (x_rest m a));;;
        XOk (match r with
             | Some i => Vptr (p ,, o_sub σ Tuchar (Z.of_N i))
             | None => Vptr nullptr
             end, m)
    | MFstrlen , [va] =>
        a ← x_arg_addr va;;;
        r ← x_find_byte m a 0 (x_rest m a);;;
        match r with
        | Some i => XOk (Vint (Z.of_N i), m)
        | None => XUnsup "runner: a string without an end"
        end
    | MFstrcmp , [va; vb] =>
        a ← x_arg_addr va;;; b ← x_arg_addr vb;;;
        r ← x_compare m true a b (N.max (x_rest m a) (x_rest m b));;;
        XOk (Vint r, m)
    | MFstrncmp , [va; vb; vn] =>
        a ← x_arg_addr va;;; b ← x_arg_addr vb;;; n ← x_arg_n vn;;;
        r ← x_compare m true a b (N.min n (x_rest m a));;;
        XOk (Vint r, m)
    | _ , _ => XUnsup "a function of the C library at these arguments"
    end.

  (** [mem_static] and [mem_static_set]: the state of the block of the
      variable. *)
  Definition x_static (m : xmem) (nm : name) : xres static_state :=
    match xaddr (_global (resolve:=σ) nm) with
    | Some a =>
        match PM.find (xkey (blk_of a)) m.(xm_zero) with
        | Some st => XOk st
        | None => XUnsup "a variable with static storage duration without storage in the machine"
        end
    | None => XUnsup "a variable with static storage duration without an address"
    end.

  Definition x_static_set (m : xmem) (nm : name) (st : static_state) : xres xmem :=
    match xaddr (_global (resolve:=σ) nm) with
    | Some a => XOk (set_zero (PM.add (xkey (blk_of a)) st) m)
    | None => XUnsup "a variable with static storage duration without an address"
    end.

  (** ** Dynamic types *)

  (** The derivations of [derivationsR tu true cls path] for the object of
      class [cls] at [p]: the object if its class has virtual functions, and
      its base subobjects. *)
  Fixpoint x_derivs (fuel : nat) (cls : globname) (p : ptr) (path : list globname)
      : list (ptr * globname * list globname) :=
    match fuel with
    | O => nil
    | S fuel =>
        match (genv_tu σ).(types) !! cls ≫= nv_struct_of with
        | Some st =>
            ((if has_vtable st then [(p, cls, path)] else nil) ++
            flat_map (fun b => x_derivs fuel b.1 (p ,, o_base σ cls b.1) (path ++ [b.1])%list)
              st.(s_bases))%list
        | None => nil
        end
    end.

  (** The addresses of the virtual bases of the object of class [cls] at
      the address [a]. *)
  Definition x_vmap (m : xmem) (a : N) (cls : globname) : list (globname * N) :=
    default nil (pm_get a cls m.(xm_vb)).

  (** The derivations of the virtual bases of the object of class [cls] at
      [p]: with [phase], the path of the virtual base [vb] starts with
      [[cls; vb]] ([vbase_settledR]); else it starts with [[vb]]
      ([vbase_ownR]). *)
  Definition x_vderivs (m : xmem) (phase : bool) (cls : globname) (p : ptr)
      : list (ptr * globname * list globname) :=
    match xaddr p with
    | Some a =>
        flat_map (fun vb => x_derivs 64 vb.1 (xptr vb.2) (if phase then [cls; vb.1] else [vb.1]))
          (x_vmap m a cls)
    | None => nil
    end.

  Definition x_set_derivs (m : xmem) (del : bool) (ds : list (ptr * globname * list globname))
      : xres xmem :=
    let ds' := omap (fun '(q, c, path) => (fun a => (a, c, path)) <$> xaddr q) ds in
    if negb (bool_decide (length ds' = length ds)) then
      XUnsup "the dynamic type of an object at a pointer without an address"
    else
      XOk (set_vt (fun vt =>
             foldl (fun vt '(a, c, path) => if del then pm_del a c vt else pm_set a c path vt)
               vt ds') m).

  (** [mem_identity]. The identity of an object of a class with virtual
      bases has its virtual bases ([wp_init_identity_all] and the others). *)
  Definition x_identity (m : xmem) (op : ident_op) (cls : globname) (p : ptr) : xres xmem :=
    x_set_derivs m (if op is IOrevert then true else false)
      (x_derivs 64 cls p [cls] ++ x_vderivs m true cls p)%list.

  (** [mem_vb_identity]. *)
  Definition x_vb_identity (m : xmem) (enter : bool) (cls : globname) (p : ptr) : xres xmem :=
    x_set_derivs m false (x_vderivs m enter cls p).

  (** The record of the addresses [vmap] of the virtual bases for the
      object of class [cls] at the address [a] and for its non-virtual base
      subobjects that have virtual bases ([vbase_facts_down]). *)
  Fixpoint x_vb_record (fuel : nat) (cls : globname) (a : N) (vmap : list (globname * N))
      (m : xmem) : xmem :=
    match fuel with
    | O => m
    | S fuel =>
        match (genv_tu σ).(types) !! cls with
        | Some (Gvstruct vs) =>
            let mine := List.filter (fun v => bool_decide (v.1 ∈ (fst <$> vs.(vs_vbases)))) vmap in
            foldl (fun m' b =>
                     match xaddr (xptr a ,, o_base σ cls b.1) with
                     | Some ab => x_vb_record fuel b.1 ab vmap m'
                     | None => m'
                     end)
              (set_vb (pm_set a cls mine) m) vs.(vs_struct).(s_bases)
        | _ => m
        end
    end.

  (** [mem_vbases]: the virtual bases are at the offsets that the AST has
      for a complete object of the class ([vs_vbases]). The memory keeps
      storage for each one. *)
  Definition x_vbases (m : xmem) (cls : globname) (p : ptr)
      : xres (list (globname * ptr) * xmem) :=
    match xaddr p , (genv_tu σ).(types) !! cls with
    | Some a , Some (Gvstruct vs) =>
        let vmap := (fun v => (v.1, a + Z.to_N (v.2.(li_offset) `div` 8))) <$> vs.(vs_vbases) in
        let m1 := x_vb_record 64 cls a vmap m in
        let m2 := foldl (fun m' v => x_vb_record 64 v.1 v.2 vmap m') m1 vmap in
        let m3 := foldl (fun m' v => set_objs (pm_set v.2 v.1 XSkept) m') m2 vmap in
        XOk ((fun v => (v.1, xptr v.2)) <$> vmap, m3)
    | None , _ => XUnsup "an object with virtual bases at a pointer without an address"
    | _ , _ => XUnsup "a class that is not a class with virtual bases"
    end.

  (** [mem_vbase]. *)
  Definition x_vbase (m : xmem) (cls vb : globname) (p : ptr) : xres ptr :=
    match xaddr p with
    | Some a =>
        match List.find (fun v => bool_decide (v.1 = vb)) (x_vmap m a cls) with
        | Some v => XOk (xptr v.2)
        | None =>
            XUnsup "the location of a virtual base of an object that the machine did not construct"
        end
    | None => XUnsup "a virtual base of an object at a pointer without an address"
    end.

  (** [mem_vphase]: the object of class [phase] with the identity path
      [[phase]] whose virtual base [vb] is at [pvb]. The memory has the
      path only for a class with virtual functions of its own
      ([has_vtable]); for another class, the result is the one object of
      the class [phase] with this virtual base, if there is exactly one. *)
  Definition x_vphase (m : xmem) (phase vb : globname) (pvb : ptr) : xres ptr :=
    match xaddr pvb with
    | Some avb =>
        let cands :=
          PM.fold (fun k l acc =>
                     let a := Pos.pred_N k in
                     match assoc_get phase l with
                     | Some vmap =>
                         if existsb (fun v => bool_decide (v.1 = vb) && bool_decide (v.2 = avb)) vmap
                         then a :: acc else acc
                     | None => acc
                     end) m.(xm_vb) nil in
        match List.filter (fun a => bool_decide (pm_get a phase m.(xm_vt) = Some [phase])) cands ,
              cands with
        | a :: _ , _ => XOk (xptr a)
        | nil , [a] => XOk (xptr a)
        | nil , _ => XUnsup "the object in construction that has this virtual base"
        end
    | None => XUnsup "a virtual base at a pointer without an address"
    end.

  Definition x_derivation (m : xmem) (p : ptr) (cls : globname) : xres (list globname) :=
    match xaddr p with
    | Some a =>
        match pm_get a cls m.(xm_vt) with
        | Some ((_ :: _) as path) => XOk path
        | _ =>
            XUb "the dynamic type of an object that is outside its lifetime or under construction ([class.cdtor]/4)"
        end
    | None => XUnsup "the dynamic type of an object at a pointer without an address"
    end.

  (** ** Objects of type <<std::type_info>> ([mem_type_info])

      The object for the type [ty] is the global object with the name
      [x_ti_name ty]: one object for each type, up to the qualifiers and
      the reference at the top ([expr.typeid]/5). The machine has these
      objects from the start of the program ([expr.typeid]/1). The runner
      adds one to the memory at its first use ([x_type_info]): storage for
      an object of the class [t], with each field of pointer type equal to
      a pointer to a string that is different for each type (the result of
      <<name>> in libstdc++, which compares the objects with it). The
      string is the name of the Itanium C++ ABI where [x_mangle] gives it;
      else it is a string that is not such a name. *)

  Definition x_ti_name (ty : type) : name :=
    Nglobal (Nfunction function_qualifiers.N "typeinfo for"
               [drop_qualifiers (drop_reference (drop_qualifiers ty))]).

  (** The name of the type [ty] in the Itanium C++ ABI (5.1.5), for the
      fundamental types, the pointers and the classes with a simple name:
      the result of <<std::type_info::name>> with Clang on x86-64. [None]
      for the other types. *)
  Fixpoint x_digits (fuel : nat) (n : N) : list N :=
    match fuel with
    | O => nil
    | S fuel =>
        if bool_decide (n < 10) then [48 + n]
        else (x_digits fuel (n `div` 10) ++ [48 + n `mod` 10])%list
    end.

  Definition x_str (s : PrimString.string) : list N :=
    (fun c => Z.to_N (Uint63.to_Z c)) <$> PrimStringAxioms.to_list s.

  Fixpoint x_mangle (ty : type) : option (list N) :=
    match ty with
    | Tvoid => Some [118]
    | Tbool => Some [98]
    | Tnullptr => Some [68; 110]
    | Tnum int_rank.Ichar Signed => Some [97]
    | Tnum int_rank.Ichar Unsigned => Some [104]
    | Tnum int_rank.Ishort Signed => Some [115]
    | Tnum int_rank.Ishort Unsigned => Some [116]
    | Tnum int_rank.Iint Signed => Some [105]
    | Tnum int_rank.Iint Unsigned => Some [106]
    | Tnum int_rank.Ilong Signed => Some [108]
    | Tnum int_rank.Ilong Unsigned => Some [109]
    | Tnum int_rank.Ilonglong Signed => Some [120]
    | Tnum int_rank.Ilonglong Unsigned => Some [121]
    | Tnum int_rank.I128 Signed => Some [110]
    | Tnum int_rank.I128 Unsigned => Some [111]
    | Tchar_ char_type.Cchar => Some [99]
    | Tchar_ char_type.Cwchar => Some [119]
    | Tfloat_ float_type.Ffloat => Some [102]
    | Tfloat_ float_type.Fdouble => Some [100]
    | Tptr t => cons 80 <$> x_mangle t
    | Tqualified q t =>
        if q_volatile q then None
        else if q_const q then cons 75 <$> x_mangle t
        else x_mangle t
    | Tnamed (Nglobal (Nid s)) => Some (x_digits 20 (lengthN (x_str s)) ++ x_str s)%list
    | _ => None
    end.

  Definition x_type_info (m : xmem) (ty t : type) : xres (ptr * xmem) :=
    let p := _global (resolve:=σ) (x_ti_name ty) in
    match xaddr p with
    | None => XUnsup "a std::type_info object without an address"
    | Some a =>
        match PM.find (xkey (blk_of a)) m.(xm_blocks) with
        | Some _ => XOk (p, m)
        | None =>
            cls ← x_cls t;;;
            let chars :=
              (default (63 :: x_digits 40 (blk_of a))
                 (x_mangle (drop_qualifiers (drop_reference (drop_qualifiers ty)))) ++ [0])%list in
            '(pn, m1) ← x_alloc_array m Tchar (lengthN chars);;;
            match xaddr pn with
            | None => XUnsup "a std::type_info object without an address"
            | Some an =>
                let m2 :=
                  set_arrays (PM.remove (xkey an))
                    (set_cells (fun cs =>
                       (foldl (fun acc ch =>
                                 (N.succ acc.1, PM.add (xkey (an + acc.1)) (XCell Tchar (Vchar ch) true) acc.2))
                          (0, cs) chars).2) m1) in
                let m3 :=
                  set_vt (pm_set a cls [cls])
                    (set_objs (pm_set a cls XSopen)
                       (set_blocks (PM.add (xkey (blk_of a)) (N.max 1 (default 1 (size_of σ t)), XKobj)) m2)) in
                match (genv_tu σ).(types) !! cls with
                | Some (Gstruct st) =>
                    XOk (p, foldl (fun m' mb =>
                                     match xaddr (p ,, o_field σ (Field cls mb.(mem_name))) ,
                                           scalar_type mb.(mem_type) with
                                     | Some af , Some (Tptr pty, _) =>
                                         set_cells (PM.add (xkey af) (XCell (Tptr pty) (Vptr pn) false)) m'
                                     | Some af , _ => x_place m mb.(mem_type) af m'
                                     | None , _ => m'
                                     end) m3 st.(s_fields))
                | _ => XOk (p, m3)
                end
            end
        end
    end.

  (** ** Code *)

  Definition x_code (m : xmem) (p : ptr) : option ObjValue :=
    a ← xaddr p; PM.find (xkey a) m.(xm_code).

  (** ** References and pointer operators *)

  (** The bounds of the live block of the address [a]. *)
  Definition x_bounds (m : xmem) (a : N) : option (N * N) :=
    match PM.find (xkey (blk_of a)) m.(xm_blocks) with
    | Some (sz, _) => Some (blk_base (blk_of a), blk_base (blk_of a) + sz)
    | None => None
    end.

  (** The alignment of a valid reference to [ty]: a base class subobject with
      virtual bases can have a lower alignment than a complete object. *)
  Definition x_ref_align (ty : type) : option N :=
    match drop_qualifiers ty with
    | Tnamed cls =>
        match (genv_tu σ).(types) !! cls with
        | Some (Gvstruct vs) => Some vs.(vs_nv_alignment)
        | _ => x_align_of σ ty
        end
    | _ => x_align_of σ ty
    end.

  (** [mem_ref]: [p] is in the bounds of a live block, or it is the address
      of code. The position after the last byte is in the bounds. *)
  Definition x_ref (m : xmem) (ty : type) (p : ptr) : xres unit :=
    match xaddr p with
    | None => XUnsup "a reference through a pointer without an address"
    | Some a =>
        if bool_decide (a < blk_base 1) then
          XUb "a reference through a null pointer ([expr.unary.op]/1)"
        else
          match x_bounds m a with
          | Some (lo, hi) =>
              if negb (bool_decide (a <= hi)) then
                XUb "a reference outside the bounds of the storage ([expr.add]/4)"
              else if negb (bool_decide (a `mod` default 1 (x_ref_align ty) = 0)) then
                XUb "a reference to an address without the alignment of the type ([basic.align]/1)"
              else XOk tt
          | None =>
              match PM.find (xkey a) m.(xm_code) with
              | Some _ => XOk tt
              | None =>
                  if blk_issued m (blk_of a) then
                    XUb "a reference to an object after the end of its storage ([basic.stc.general]/4)"
                  else XUnsup "a reference to an object without storage in this translation unit"
              end
          end
    end.

  Definition x_ptr_add (m : xmem) (ety : type) (p : ptr) (i : Z) : xres val :=
    let p' := p .[ erase_qualifiers ety ! i ] in
    match xaddr p , xaddr p' with
    | Some a , Some a' =>
        if bool_decide (a < blk_base 1) then
          if bool_decide (i = 0%Z) then XOk (Vptr p)
          else XUb "arithmetic on a null pointer ([expr.add]/4)"
        else
          match x_bounds m a with
          | Some (lo, hi) =>
              if bool_decide (lo <= a' <= hi) then XOk (Vptr p')
              else XUb "pointer arithmetic outside the bounds of the storage ([expr.add]/4)"
          | None => XUnsup "arithmetic on a pointer to storage that ended"
          end
    | _ , _ => XUnsup "arithmetic on a pointer without an address"
    end.

  (** [mem_binop]: the operators on pointers. *)
  Definition x_binop_mem (m : xmem) (tu : translation_unit) (o : BinOp) (t1 t2 t : type)
      (v1 v2 : val) : xres val :=
    match o , drop_qualifiers t1 , drop_qualifiers t2 , v1 , v2 with
    | Badd , Tptr ety , _ , Vptr p , Vint i => x_ptr_add m ety p i
    | Badd , _ , Tptr ety , Vint i , Vptr p => x_ptr_add m ety p i
    | Bsub , Tptr ety , Tptr _ , Vptr p , Vptr q =>
        match xaddr p , xaddr q , size_of σ (erase_qualifiers ety) with
        | Some a , Some b , Some sz =>
            if bool_decide (a = b) then XOk (Vint 0)
            else if bool_decide (blk_of a = blk_of b) && bool_decide (0 < sz) &&
                    bool_decide (blk_base 1 <= a)
            then XOk (Vint ((Z.of_N a - Z.of_N b) `quot` Z.of_N sz))
            else XUb "a difference of pointers into different arrays ([expr.add]/5)"
        | _ , _ , _ => XUnsup "a difference of pointers without addresses"
        end
    | Bsub , Tptr ety , _ , Vptr p , Vint i => x_ptr_add m ety p (- i)
    | (Beq | Bneq) , _ , _ , Vptr p , Vptr q =>
        match xaddr p , xaddr q with
        | Some a , Some b =>
            XOk (Vbool (if o is Beq then bool_decide (a = b) else negb (bool_decide (a = b))))
        | _ , _ => XUnsup "a comparison of pointers without addresses"
        end
    | (Blt | Bgt | Ble | Bge) , _ , _ , Vptr p , Vptr q =>
        match xaddr p , xaddr q with
        | Some a , Some b =>
            if bool_decide (blk_of a = blk_of b) then
              XOk (Vbool (match o with
                          | Blt => bool_decide (a < b)
                          | Bgt => bool_decide (b < a)
                          | Ble => bool_decide (a <= b)
                          | _ => bool_decide (b <= a)
                          end))
            else XUnsup "a comparison of pointers into different objects (the result is unspecified, [expr.rel]/4)"
        | _ , _ => XUnsup "a comparison of pointers without addresses"
        end
    | _ , _ , _ , _ , _ => XUnsup "this operator on pointers"
    end.

  (** The comparisons of pointers whose result C++ leaves open. For a
      relational operator, the pointers point into different live blocks
      ([expr.rel]/4). For [==] and [!=], one pointer points past the end of a
      block, and the other one to the start of another block
      ([expr.eq]/3.1). The storage of a dead block can be that of a newer block
      in the compiled program, and the runner does not use an address again: each
      comparison with such a pointer is open. *)
  Definition x_cmp_open (m : xmem) (o : BinOp) (v1 v2 : val) : bool :=
    match v1 , v2 with
    | Vptr p , Vptr q =>
        match xaddr p , xaddr q with
        | Some a , Some b =>
            if bool_decide (blk_of a = blk_of b) then false
            else
              match PM.find (xkey (blk_of a)) m.(xm_blocks) ,
                    PM.find (xkey (blk_of b)) m.(xm_blocks) with
              | Some (sa, _) , Some (sb, _) =>
                  match o with
                  | Blt | Bgt | Ble | Bge => true
                  | Beq | Bneq =>
                      bool_decide (0 < sa) && bool_decide (a = blk_base (blk_of a) + sa) && bool_decide (b = blk_base (blk_of b)) ||
                      bool_decide (0 < sb) && bool_decide (b = blk_base (blk_of b) + sb) && bool_decide (a = blk_base (blk_of a))
                  | _ => false
                  end
              | _ , _ =>
                  let dead n := blk_issued m n &&
                    (if PM.find (xkey n) m.(xm_blocks) is None then true else false) in
                  bool_decide (blk_base 1 <= a) && bool_decide (blk_base 1 <= b) &&
                  (dead (blk_of a) || dead (blk_of b)) &&
                  match o with Blt | Bgt | Ble | Bge | Beq | Bneq => true | _ => false end
              end
        | _ , _ => false
        end
    | _ , _ => false
    end.

  (** ** Operations that show an address

      The address of an object is one of many choices ([xnext]), and it is
      visible when the bytes of a pointer become a number. *)

  (** The byte at the address [a] is a byte of a pointer. *)
  Definition x_ptr_byte (m : xmem) (a : N) : bool :=
    match x_cover m a with
    | Some (a0, c) =>
        match x_cell_bytes c with
        | XOk bs => if bs !! N.to_nat (a - a0) is Some (XBptr _ _) then true else false
        | _ => false
        end
    | None => false
    end.

  (** An object of this type keeps the bytes of a pointer as they are. *)
  Definition x_keeps_ptr (ty : type) : bool :=
    match drop_qualifiers ty with
    | Tptr _ | Tref _ | Trv_ref _ | Tnum int_rank.Ichar Unsigned => true
    | _ => false
    end.

  (** A load at the type [ty] from [p]. *)
  Definition x_shows_load (m : xmem) (ty : type) (p : ptr) : bool :=
    if x_keeps_ptr ty then false else
    match xaddr p with
    | Some a =>
        if (if PM.find (xkey a) m.(xm_cells) is Some c
            then bool_decide (erase_qualifiers c.(xc_ty) = erase_qualifiers ty) else false) then false
        else existsb (fun i => x_ptr_byte m (a + i)) (seqN 0 (x_size ty))
    | None => false
    end.

  (** A store of the value [v] to [p]: one byte of a pointer into an object
      that does not keep it. *)
  Definition x_shows_store (m : xmem) (p : ptr) (v : val) : bool :=
    match v , xaddr p with
    | Vraw r , Some a =>
        match raw_to r , x_cover m a with
        | XBptr _ _ , Some (_, c) => negb (x_keeps_ptr c.(xc_ty))
        | _ , _ => false
        end
    | _ , _ => false
    end.

  (** A call of the function [f] of the C library: a copy of bytes of a
      pointer into an object that does not keep them, or a search or a
      comparison of such bytes. The number of bytes can be larger than the
      storage: then the call has undefined behavior. *)
  Definition x_shows_fn (m : xmem) (f : mem_fn) (vs : list val) : bool :=
    let any (p : ptr) (n : N) :=
      if xaddr p is Some a
      then foldN (fun r i => r || x_ptr_byte m (a + i)) (N.min n (x_rest m a)) false
      else false in
    match f , vs with
    | (MFmemcpy | MFmemmove) , [Vptr d; Vptr s; Vint n] =>
        match xaddr d , xaddr s with
        | Some d , Some s =>
            foldN (fun r i =>
              r || (x_ptr_byte m (s + i) &&
                    (if x_cover m (d + i) is Some (_, c) then negb (x_keeps_ptr c.(xc_ty)) else false)))
              (N.min (Z.to_N n) (N.min (x_rest m d) (x_rest m s))) false
        | _ , _ => false
        end
    | MFmemchr , [Vptr p; _; Vint n] => any p (Z.to_N n)
    | MFstrlen , [Vptr p] => any p (if xaddr p is Some a then x_rest m a else 0)
    | (MFmemcmp | MFstrncmp) , [Vptr p; Vptr q; Vint n] => any p (Z.to_N n) || any q (Z.to_N n)
    | MFstrcmp , [Vptr p; Vptr q] =>
        let all p := any p (if xaddr p is Some a then x_rest m a else 0) in all p || all q
    | _ , _ => false
    end.

  (** [m_binop]: the operator on pointers if an operand has a pointer type,
      else the operator of [x_binop_pure]. *)
  Definition x_binop (m : xmem) (tu : translation_unit) (o : BinOp) (t1 t2 t : type)
      (w1 w2 : val) : xres val :=
    match drop_qualifiers t1 , drop_qualifiers t2 with
    | Tptr _ , _ | _ , Tptr _ => x_binop_mem m tu o t1 t2 t w1 w2
    | _ , _ => x_binop_pure σ tu o t1 t2 t w1 w2
    end.

  (** [m_arith]. *)
  Definition x_arith (m : xmem) (tu : translation_unit) (o : BinOp)
      (from tl tr resT to : type) (w1 w2 : val) : xres val :=
    c ← x_convert σ tu from tl w1;;;
    r ← x_binop m tu o tl tr resT c w2;;;
    x_convert σ tu resT to r.
End mem.

(** ** Variable arguments *)

Section va.
  Context (σ : genv) `{RB : RawBytes}.

  (** The value of <<va_arg>> at the type [t] for an argument of the type
      [aty] with the value [v] (C17 7.16.1.1/2). *)
  Definition x_va_view (aty t : type) (v : val) : xres val :=
    let bad := XUb "va_arg at a type that is not compatible with the type of the argument ([cstdarg.syn], C17 7.16.1.1/2)" in
    let bytes ty :=
      match ty with
      | Tvoid | Tchar_ char_type.Cchar | Tnum int_rank.Ichar _ => true
      | _ => false
      end in
    let aty := forget_align (erase_qualifiers aty) in
    let t := forget_align (erase_qualifiers t) in
    if bool_decide (aty = t) then XOk v else
    match aty , t , v with
    | Tnum r _ , Tnum r' sgn , Vint z =>
        if bool_decide (r = r') then
          if bool_decide (z = match sgn with
                              | Signed => to_signed (int_rank.bitsize (genv_abi σ) r) z
                              | Unsigned => to_unsigned (int_rank.bitsize (genv_abi σ) r) z
                              end)
          then XOk v
          else XUb "va_arg at a type that does not have the value of the argument (C17 7.16.1.1/2)"
        else bad
    | Tptr a , Tptr b , _ => if bytes a && bytes b then XOk v else bad
    | (Tenum _ | Tnamed _ | Tnullptr) , _ , _ | _ , (Tenum _ | Tnamed _ | Tnullptr) , _ =>
        XUnsup "va_arg at a class or enumeration type, or for an argument of such a type"
    | _ , _ , _ => bad
    end.

  Definition x_va (m : xmem) (op : va_op) : xres (val * xmem) :=
    let addr (p : ptr) : xres N :=
      match xaddr σ p with Some a => XOk a | None => XUnsup "a va_list without an address" end in
    let new_obj sz x :=
      let '(a, m) := x_new_block m sz XKobj in
      XOk (Vptr (xptr σ a), set_va (PM.add (xkey a) x) m) in
    let end_obj a := XOk (Vvoid, x_end_block XKobj a (set_va (PM.remove (xkey a)) m)) in
    let list_at (a : N) : xres (option xva_list) :=
      match PM.find (xkey a) m.(xm_va) with
      | Some (XVlist l) => XOk l
      | _ => XUb "the use of a pointer that does not point to a va_list (C17 7.16)"
      end in
    let live d (a : N) : xres xva_list :=
      l ← list_at a;;;
      match l with
      | None => XUb "the use of a va_list without va_start or va_copy (C17 7.16.1)"
      | Some l =>
          if (d <? l.(xl_reader))%nat then
            XUb "the use of a va_list after a called function read an argument from it (C17 7.16/3)"
          else XOk l
      end in
    let set a l := XOk (Vvoid, set_va (PM.add (xkey a) (XVlist l)) m) in
    let start d a args :=
      l ← list_at a;;;
      match l with
      | None => set a (Some (XVaList args d d))
      | Some _ => XUb "va_start or va_copy for a va_list without a va_end before (C17 7.16.1/1)"
      end in
    match op with
    | VAalloc va => new_obj 1 (XVargs va)
    | VAfree p => a ← addr p;;; end_obj a
    | VAlist => new_obj 24 (XVlist None)
    | VAunlist p =>
        a ← addr p;;;
        l ← list_at a;;;
        match l with
        | None => end_obj a
        | Some _ => XUb "a va_start or a va_copy without a va_end (C17 7.16.1/1)"
        end
    | VAstart d ap va =>
        if bool_decide (va = nullptr) then
          XUb "va_start with a last parameter of a type that the default argument promotions change ([cstdarg.syn]/1)"
        else
          a ← addr ap;;;
          g ← addr va;;;
          match PM.find (xkey g) m.(xm_va) with
          | Some (XVargs args) => start d a args
          | _ => XUnsup "va_start without the variable arguments of the call"
          end
    | VAcopy d dst src =>
        a ← addr dst;;;
        b ← addr src;;;
        l ← live d b;;;
        start d a l.(xl_args)
    | VAend d ap =>
        a ← addr ap;;;
        l ← list_at a;;;
        match l with
        | None => XUb "va_end for a va_list without va_start or va_copy (C17 7.16.1.3/2)"
        | Some l =>
            if Nat.eqb d l.(xl_owner) then set a None
            else XUb "va_end in another function than va_start or va_copy (C17 7.16.1/1)"
        end
    | VAarg d param ap ty =>
        a ← addr ap;;;
        l ← live d a;;;
        match l.(xl_args) with
        | nil => XUb "va_arg without a next argument (C17 7.16.1.1/2)"
        | (aty, p) :: args =>
            v ← x_load σ m (erase_qualifiers aty) p;;;
            v' ← x_va_view aty ty v;;;
            XOk (v', set_va (PM.add (xkey a) (XVlist (Some (XVaList args l.(xl_owner) (if param then d else l.(xl_reader)))))) m)
        end
    end.
End va.

(** ** The code of the symbols *)

(** The functions of the C++ runtime and of the C library that the runner
    gives a body: the allocation and deallocation functions of the standard
    library ([new.delete]), and the functions on the bytes of objects
    ([BOmem]). The names are those of [builtin_decode]. The deallocation
    functions for the placement form have no effect
    ([new.delete.placement]). Another allocation or deallocation function
    without a body has no code. *)
Definition runtime_body (n : obj_name) : option FunctionBody :=
  let nothrow : type :=
    Tref (Tqualified QC (Tnamed (Nscoped (Nglobal (Nid "std")) (Nid "nothrow_t")))) in
  let rest (args : list type) : bool :=
    match args with
    | nil => true
    | [t] => bool_decide (t = Talign_val_t) || bool_decide (t = nothrow)
    | [t1; t2] => bool_decide (t1 = Talign_val_t) && bool_decide (t2 = nothrow)
    | _ => false
    end in
  let size (t : type) : bool :=
    match t with Tnum (int_rank.Ilong | int_rank.Iint | int_rank.Ilonglong) Unsigned => true | _ => false end in
  match n with
  | Nglobal (Nop _ (OONew arr) args) =>
      match args with
      | [_; Tptr Tvoid] => Some (Builtin "operator new(placement)")
      | _ :: args =>
          if rest args then Some (Builtin (if arr then "operator new[]" else "operator new")) else None
      | nil => None
      end
  | Nglobal (Nop _ (OODelete arr) args) =>
      match args with
      | [_; Tptr Tvoid] => Some (Impl (Sseq nil))
      | _ :: args =>
          if rest args then Some (Builtin (if arr then "operator delete[]" else "operator delete"))
          else match args with
               | t :: args =>
                   if size t && rest args
                   then Some (Builtin (if arr then "operator delete[](sized)" else "operator delete(sized)"))
                   else None
               | nil => None
               end
      | nil => None
      end
  (* The functions of the C library on the bytes of objects. They have C
     language linkage: a C++ function with the same name is another function. *)
  | Nglobal (Nid nm) =>
      match builtin_decode nm with
      | Some (BOmem _) => Some (Builtin nm)
      | _ => None
      end
  (* The header <<cstring>> of glibc declares two C++ overloads of
     <<memchr>>. *)
  | Nglobal (Nfunction _ nm [Tptr t; Tnum int_rank.Iint Signed; Tnum int_rank.Ilong Unsigned]) =>
      if bool_decide (nm = "memchr") && bool_decide (drop_qualifiers t = Tvoid)
      then Some (Builtin nm) else None
  | _ => None
  end.

(** The code of the symbol [n] with the value [o] in the translation unit. A
    function without a body gets the body of the runtime
    ([runtime_body]). *)
Definition sym_code (n : obj_name) (o : ObjValue) : option ObjValue :=
  match o with
  | Ovar _ _ => None
  | Ofunction f =>
      Some match f.(f_body) , runtime_body n with
           | None , (Some _) as b =>
               Ofunction (Build_Func f.(f_return) f.(f_params) f.(f_cc) f.(f_arity)
                            f.(f_exception) f.(f_attrs) b)
           | _ , _ => o
           end
  | _ => Some o
  end.

(** ** The instance of [MachineMem]

    Each relation is the graph of its function, but for [mem_binop]: it also
    has both results of a comparison that C++ leaves open ([x_cmp_open]). [xstep]
    has more results: the addresses of new objects ([set_down]), and the results
    of <<memcmp>>. The operations that the
    functions do not compute have no result. [mem_type_info] does not have
    the first use of a type, which adds the object to the memory. The code is that of the
    symbols of the translation unit: the runner puts it in the memory at the
    start ([xm_code], [load_code]), and no step changes it. *)
#[local] Instance xmem_mem `{RB : RawBytes} : MachineMem :=
{| mem := xmem
 ; mem_load σ m ty p v := x_load σ m ty p = XOk v
 ; mem_store σ m ty c p v m' := x_store σ m ty c p v = XOk m'
 ; mem_alloc σ m ty p m' := x_alloc σ m ty = XOk (p, m')
 ; mem_free σ m ty p m' := x_free σ m ty p = XOk m'
 ; mem_retag σ m ty b b' p m' := x_retag σ m ty b b' p = XOk m'
 ; mem_binop σ m tu o t1 t2 t v1 v2 v' :=
    x_binop_mem σ m tu o t1 t2 t v1 v2 = XOk v' \/
    (x_cmp_open σ m o v1 v2 = true /\ exists b, v' = Vbool b)
 ; mem_code σ p o :=
     exists n o0, (genv_tu σ).(symbols) !! n = Some o0 /\ sym_code n o0 = Some o /\
       xaddr σ (_global (resolve:=σ) n) = xaddr σ p /\ xaddr σ p <> None
 ; mem_ref σ m ty p := x_ref σ m ty p = XOk tt
 ; mem_alloc_array σ m ty n p m' := x_alloc_array σ m ty n = XOk (p, m')
 ; mem_claim_array σ m ty n p m' := x_claim_array σ m ty n p = XOk m'
 ; mem_derivation σ m p cls path := x_derivation σ m p cls = XOk path
 ; mem_alloc_obj σ m ty p m' := x_alloc_obj σ m ty = XOk (p, m')
 ; mem_claim_obj σ m ty p m' := x_claim_obj σ m ty p = XOk m'
 ; mem_free_obj σ m ty p m' := x_free_obj σ m ty p = XOk m'
; mem_abandon σ m p m' := x_abandon σ m p = XOk m'
 ; mem_keep_obj σ m ty p m' := x_keep_obj σ m ty p = XOk m'
 ; mem_open_struct σ m cls p m' := x_open_struct σ m cls p = XOk m'
 ; mem_close_struct σ m cls p m' := x_close_struct σ m cls p = XOk m'
 ; mem_identity σ m op cls p m' := x_identity σ m op cls p = XOk m'
 ; mem_type_info σ m ty t p := x_type_info σ m ty t = XOk (p, m)
 ; mem_bf_load σ m p cls run f z := False
 ; mem_bf_store σ m p cls run f z m' := False
 ; mem_new_obj σ m ty ps pobj m' := x_new_obj σ m ty ps = XOk (pobj, m')
 ; mem_alloc_storage σ m k n p m' := x_alloc_storage σ m k n = XOk (p, m')
 ; mem_free_storage σ m k osz p m' := x_free_storage σ m k osz p = XOk m'
 ; mem_end_new σ m md ty p ps m' := x_end_new σ m md ty p = XOk (ps, m')
 ; mem_new_array σ m ety p n := x_new_array σ m ety p = XOk n
 ; mem_open_union σ m cls oi p m' := x_open_union σ m cls oi p = XOk m'
 ; mem_close_union σ m cls p m' := x_close_union σ m cls p = XOk m'
 ; mem_copy_union σ m cls src dst m' := x_copy_union σ m cls src dst = XOk m'
 ; mem_union_active σ m cls p oi := x_union_active σ m cls p = XOk oi
 ; mem_static σ m nm st := x_static σ m nm = XOk st
 ; mem_static_set σ m nm st m' := x_static_set σ m nm st = XOk m'
 ; mem_fn_run σ m f vs v m' := x_mem_fn σ m f vs = XOk (v, m')
 ; mem_vbases σ m cls p vps m' := x_vbases σ m cls p = XOk (vps, m')
 ; mem_vbase σ m cls vb p pvb := x_vbase σ m cls vb p = XOk pvb
 ; mem_vb_identity σ m enter cls p m' := x_vb_identity σ m enter cls p = XOk m'
 ; mem_vphase σ m phase vb pvb pd := x_vphase σ m phase vb pvb = XOk pd
 ; mem_va σ m op v m' := x_va σ m op = XOk (v, m') |}.
