(* Copyright (c) 2026 SkyLabs AI, Inc.
   This software is distributed under the terms of the BedRock Open-Source License.
   See the LICENSE-BedRock file in the repository root for details. *)

(* Claude (an AI model of Anthropic) wrote this file.

   The command of the runner of [model/opsem/exec/run.v].

     opsem_runner [--fuel N] [--why] UNIT.tu NAME...

   UNIT.tu is a translation unit in the OCaml Marshal format (the extracted
   value of the Rocq term; see dump_tu.ml). Each NAME is a function of the
   unit without parameters. The command prints one line "NAME = RESULT" for
   each NAME. RESULT is the value of the call, "UB", "unsupported: TEXT",
   "out of fuel", or "startup: RESULT" for a stop in the initialization of
   the global objects. With --why, a second line "# NAME: TEXT" gives the
   reason of each "UB". *)

module R = Runner_x

(* The address of a global object. An object without a name has its address
   in its name ([Runner_x.anon_addr]). An object with a name gets the base
   address of a new block: block numbers from 2^30, in the order of the
   first use. The runner gives the numbers of its other blocks from 1
   ([xm_next]); it makes fewer than 2^30 blocks in a run, thus two objects
   do not have the same address. *)
let named : (Obj.t, int) Hashtbl.t = Hashtbl.create 64

let encode_vaddr (o : Obj.t) : Obj.t =
  match R.anon_addr (Obj.obj o) with
  | Some a -> Obj.repr a
  | None ->
    let k =
      match Hashtbl.find_opt named o with
      | Some k -> k
      | None ->
        let k = Hashtbl.length named in
        Hashtbl.add named o k;
        k
    in
    Obj.repr (Big_int_Z.shift_left_big_int (Big_int_Z.big_int_of_int (0x40000000 + k)) 32)

let () =
  Hooks.align_of := (fun s t -> Obj.repr (R.x_align_of (Obj.obj s) (Obj.obj t)));
  Hooks.encode_vaddr := encode_vaddr;
  Hooks.raw_byte_eq := (fun a b -> R.xbyte_eq_dec (Obj.obj a) (Obj.obj b))

(* The raw bytes are the bytes of the runner. *)
let raw_bytes : R.rawBytes = { R.raw_of = Obj.repr; R.raw_to = Obj.obj }

let rec render (r : R.report) : string * string option =
  match r with
  | R.RValue v ->
    ((match v with
      | R.VALUES_INTF_AXIOM.Vint z -> Big_int_Z.string_of_big_int z
      | R.VALUES_INTF_AXIOM.Vchar n -> Big_int_Z.string_of_big_int n
      | R.VALUES_INTF_AXIOM.Vptr _ -> "pointer"
      | R.VALUES_INTF_AXIOM.Vfloat _ -> "float"
      | _ -> "value"),
     None)
  | R.RVoid -> ("void", None)
  | R.RUb why -> ("UB", Some (Pstring.to_string why))
  | R.RUnsup why -> ("unsupported: " ^ Pstring.to_string why, None)
  | R.RLoop -> ("unsupported: a form the machine loops on", None)
  | R.RFuel -> ("out of fuel", None)
  | R.RStartup r ->
    let s, why = render r in
    ("startup: " ^ s, why)

let () =
  let fuel = ref 10_000_000 and why = ref false and args = ref [] in
  let rec parse = function
    | "--fuel" :: n :: rest -> fuel := int_of_string n; parse rest
    | "--why" :: rest -> why := true; parse rest
    | a :: rest -> args := a :: !args; parse rest
    | [] -> ()
  in
  parse (List.tl (Array.to_list Sys.argv));
  match List.rev !args with
  | [] -> prerr_endline "usage: opsem_runner [--fuel N] [--why] UNIT.tu NAME..."; exit 2
  | file :: names ->
    let ic = open_in_bin file in
    let tu : R.translation_unit = Marshal.from_channel ic in
    close_in ic;
    let ids = List.map Pstring.unsafe_of_string names in
    let results =
      try R.run_unit raw_bytes tu (Big_int_Z.big_int_of_int !fuel) ids
      with
      | Stack_overflow ->
        List.map (fun n -> (n, R.RUnsup (Pstring.unsafe_of_string "runner: stack overflow"))) ids
      | Failure msg ->
        List.map (fun n -> (n, R.RUnsup (Pstring.unsafe_of_string ("runner: failure: " ^ msg)))) ids
    in
    List.iter
      (fun (name, r) ->
        let name = Pstring.to_string name in
        let s, reason = render r in
        Printf.printf "%s = %s\n" name s;
        match reason with
        | Some w when !why -> Printf.printf "# %s: %s\n" name w
        | _ -> ())
      results
