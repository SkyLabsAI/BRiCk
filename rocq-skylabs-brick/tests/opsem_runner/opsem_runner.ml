(* Copyright (c) 2026 SkyLabs AI, Inc.
   This software is distributed under the terms of the BedRock Open-Source License.
   See the LICENSE-BedRock file in the repository root for details. *)

(* Claude (an AI model of Anthropic) wrote this file.

   The command of the runner of [model/opsem/exec/run.v]. README.md in this
   directory has the instructions and the limits. *)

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

(* ---- The choices of a run ---- *)

(* The machine is nondeterministic. A run with a seed takes one path
   ([R.ch_seed]). The mode [--all] runs each path: the choices along a path
   are a list of numbers ([R.ch_along]). *)

let big = Big_int_Z.big_int_of_int
let int = Big_int_Z.int_of_big_int

(* The path after the path of [ch], in depth-first order. The result does not
   have the first [skip] choices, which do not change. *)
let next_path (skip : int) (ch : R.xchoices) : Big_int_Z.big_int list option =
  let rec go len = function
    | (i, n) :: log when len > skip ->
      if int i + 1 < int n then
        let before = List.filteri (fun k _ -> k < len - 1 - skip) log in
        Some (List.rev_append (List.map fst before) [big (int i + 1)])
      else go (len - 1) log
    | _ -> None
  in
  go (List.length ch.R.ch_log) ch.R.ch_log

let show_path : R.xchoices option -> string = function
  | Some ch -> "path " ^ String.concat "." (List.rev_map (fun (i, _) -> Big_int_Z.string_of_big_int i) ch.R.ch_log)
  | None -> "path ?"

let stop_report msg = R.RUnsup (Pstring.unsafe_of_string ("runner: " ^ msg))

(* A run of OCaml code of the machine. After a failure, the choices of the run
   are not known: the result is [None] for them. *)
let guard (f : unit -> R.report * R.xchoices) : R.report * R.xchoices option =
  try let r, ch = f () in (r, Some ch) with
  | Stack_overflow -> (stop_report "stack overflow", None)
  | Failure msg -> (stop_report ("failure: " ^ msg), None)

(* The run did not end: it can have another result with more fuel. *)
let rec no_fuel : R.report -> bool = function
  | R.RFuel -> true
  | R.RStartup r -> no_fuel r
  | R.RUnsup why -> Pstring.to_string why = "out of fuel"  (* [init_var] in run.v *)
  | _ -> false

(* The distinct results, in the order of the first occurrence: the text, the
   reason, the label of the first run that gives it, and the number of runs. *)
type results = (string * string option * string * int ref) list ref

let add (rs : results) (r : R.report) (label : string) =
  let s, why = render r in
  match List.find_opt (fun (s', why', _, _) -> s' = s && why' = why) !rs with
  | Some (_, _, _, n) -> incr n
  | None -> rs := !rs @ [(s, why, label, ref 1)]

let print_results why name (rs : results) (summary : string) =
  let show_reason = function
    | Some w when why -> Printf.printf "# %s: %s\n" name w
    | _ -> ()
  in
  List.iter
    (fun (s, reason, label, n) ->
      Printf.printf "%s = %s\t[%s; %d]\n" name s label !n;
      show_reason reason)
    !rs;
  Printf.printf "# %s: %s\n" name summary

type mode =
  | Seeds of int * int   (* the first seed, the number of runs *)
  | All of int           (* the largest number of paths *)
  | Path of Big_int_Z.big_int list

let usage () =
  prerr_endline
    "usage: opsem_runner [--fuel N] [--why] [--seed N] [--runs N] [--all N] [--path I.I...] UNIT.tu NAME...";
  exit 2

let () =
  let fuel = ref 10_000_000 and why = ref false and args = ref [] in
  let seed = ref None and runs = ref 1 and all = ref None and path = ref None in
  let num n = match int_of_string_opt n with Some n when n >= 0 -> n | _ -> usage () in
  let rec parse = function
    | "--fuel" :: n :: rest -> fuel := num n; parse rest
    | "--why" :: rest -> why := true; parse rest
    | "--seed" :: n :: rest -> seed := Some (num n); parse rest
    | "--runs" :: n :: rest -> runs := max 1 (num n); parse rest
    | "--all" :: n :: rest -> all := Some (max 1 (num n)); parse rest
    | "--path" :: p :: rest ->
      path := Some (List.map (fun i -> big (num i)) (List.filter (( <> ) "") (String.split_on_char '.' p)));
      parse rest
    | a :: _ when String.length a > 1 && a.[0] = '-' -> usage ()
    | a :: rest -> args := a :: !args; parse rest
    | [] -> ()
  in
  parse (List.tl (Array.to_list Sys.argv));
  let mode =
    match !path, !all with
    | Some p, _ -> Path p
    | None, Some n -> All n
    | None, None ->
      let first =
        match !seed with
        | Some n -> n
        | None -> Random.self_init (); Random.bits ()
      in
      Seeds (first, !runs)
  in
  match List.rev !args with
  | [] | [_] -> usage ()
  | file :: names ->
    let ic = open_in_bin file in
    let tu : R.translation_unit = Marshal.from_channel ic in
    close_in ic;
    let fuel = big !fuel in
    (* The startup of the program, then the call of the function [name]. The
       addresses of the global objects ([named]) belong to the run: each startup
       begins without them, and each call begins with those of its startup. *)
    let start ch =
      Hashtbl.reset named;
      let st, ch = R.startup raw_bytes tu fuel ch in
      ((st, Hashtbl.copy named), ch) in
    let call (st, names) ch name =
      Hashtbl.reset named;
      Hashtbl.iter (Hashtbl.add named) names;
      R.run_entry raw_bytes tu fuel st ch (Pstring.unsafe_of_string name) in
    let run ch name = guard (fun () -> let st, ch = start ch in call st ch name) in
    (match mode with
     | Seeds (first, runs) ->
       Printf.printf "# seed: %d%s\n" first
         (if runs > 1 then Printf.sprintf " to %d" (first + runs - 1) else "");
       (* A startup without a choice is the same for each seed. *)
       let fixed =
         let ch = R.ch_seed (big first) in
         try let st, ch' = start ch in if ch' = ch then Some st else None
         with Stack_overflow | Failure _ -> None
       in
       let run1 seed name =
         let ch = R.ch_seed (big seed) in
         match fixed with
         | Some st -> guard (fun () -> call st ch name)
         | None -> run ch name
       in
       List.iter
         (fun name ->
           if runs = 1 then begin
             let s, reason = render (fst (run1 first name)) in
             Printf.printf "%s = %s\n" name s;
             match reason with
             | Some w when !why -> Printf.printf "# %s: %s\n" name w
             | _ -> ()
           end else begin
             let rs : results = ref [] in
             for seed = first to first + runs - 1 do
               add rs (fst (run1 seed name)) (Printf.sprintf "seed %d" seed)
             done;
             print_results !why name rs (Printf.sprintf "%d runs" runs)
           end)
         names
     | Path p ->
       List.iter
         (fun name ->
           let rs : results = ref [] in
           let r, ch = run (R.ch_along p) name in
           add rs r (show_path ch);
           print_results !why name rs "1 path")
         names
     | All limit ->
       (* The states after the startup, each one once. Two states are the same only
          if their choices are both open or both not ([ch_open]). *)
       let same ((st, t), ch) ((st', t'), ch') =
         ch.R.ch_open = ch'.R.ch_open
         && Hashtbl.length t = Hashtbl.length t'
         && Hashtbl.fold (fun k n b -> b && Hashtbl.find_opt t' k = Some n) t true
         && (try compare st st' = 0 with Invalid_argument _ -> false) in
       let clear = function
         | R.XOk s -> R.XOk (R.rs_set_ch s (R.ch_along []))
         | st -> st in
       let rec starts n p acc =
         match (try Some (start (R.ch_along p)) with Stack_overflow | Failure _ -> None) with
         | None -> (List.rev acc, false)
         | Some ((st, t), ch) ->
           let x = ((clear st, t), ch) in
           let acc = if List.exists (same x) acc then acc else x :: acc in
           match next_path 0 ch with
           | None -> (List.rev acc, true)
           | Some p -> if n >= limit then (List.rev acc, false) else starts (n + 1) p acc
       in
       let starts, all_starts = starts 1 [] [] in
       List.iter
         (fun name ->
           let rs : results = ref [] and opn = ref false and n = ref 0 and complete = ref all_starts in
           if starts = [] then add rs (stop_report "a failure in the startup") "path ?";
           List.iter
             (fun (st, ch0) ->
               let skip = List.length ch0.R.ch_log in
               let rec go p =
                 if !n >= limit then complete := false
                 else begin
                   incr n;
                   let r, ch = guard (fun () -> call st { ch0 with R.ch_path = p } name) in
                   add rs r (show_path ch);
                   if no_fuel r then complete := false;
                   match ch with
                   | None -> complete := false
                   | Some ch ->
                     opn := !opn || ch.R.ch_open;
                     match next_path skip ch with
                     | None -> ()
                     | Some p -> go p
                 end
               in
               go [])
             starts;
           print_results !why name rs
             (if not !complete then Printf.sprintf "%d paths, not all" !n
              else if !opn then
                Printf.sprintf "all %d paths, but a value that C++ leaves open can change the result" !n
              else Printf.sprintf "all %d paths" !n))
         names)
