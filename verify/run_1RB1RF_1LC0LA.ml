(* Driver for the program extracted by Run_1RB1RF_1LC0LA_Extraction.v: runs rounds, counts phases, saves its state (LR_CKPT) and compares lists.
   Lists can also be read from the C++ engine: text (phase, number of blocks, "hex separator" lines, the end of the list) or NAME.000, NAME.001, ... *)
module Z0 = Z
module L0 = List
open Run_1RB1RF_1LC0LA_x
module Z = Z0
module List = L0
let b4 = Z.of_int 3
let ic = ref None and base = ref "" and part = ref 0
let nextf () = (match !ic with Some c -> close_in c | None -> ()); ic := Some (open_in_bin (Printf.sprintf "%s.%03d" !base !part)); incr part
let get n = let b = Bytes.create n in let k = ref 0 in
  while !k < n do (match !ic with None -> nextf () | _ -> ()); let c = Option.get !ic in let r = input c b !k (n - !k) in if r = 0 then nextf () else k := !k + r done; Bytes.unsafe_to_string b
let zs s = Z.of_bits s
let u () = Z.to_int (zs (get 8))
let rec exp c n = if n = 0 then [] else c :: exp c (n-1)
let load name = base := name; part := 0; ic := None;
  let h = Array.init 8 (fun i -> if i=0 then (ignore (get 8); 0) else u ()) in
  let l = ref [] in
  for i = 0 to h.(2)-1 do
    let n = u () in let bb = zs (get 16) in let w = u () in let a = zs (get (8*n)) in l := A a :: !l;
    let bb = if w > 0 then zs (get (8*(w-1))) else bb in
    if i < h.(2)-1 then l := K O :: B bb :: !l done;
  for _ = 1 to h.(3) do let c = u () in let q = zs (get 16) in
    (match Char.chr c with 'A' -> l := A q :: !l | 'B' -> l := B q :: !l
     | c -> l := exp (K (match c with 'x' -> O | 'z' -> Z | _ -> T)) (Z.to_int q) @ !l) done;
  h.(1), List.rev !l
let loadt name = let c = open_in name in
  Scanf.sscanf (input_line c) "%d %d" (fun p n -> let l = ref [] in
  for i = 1 to n do Scanf.sscanf (input_line c) "%s %s" (fun a b -> l := A (Z.of_string_base 16 a) :: !l;
    if i < n then l := K O :: B (if b.[0]='w' then Z.of_string_base 16 (String.sub b 1 (String.length b-1)) else Z.of_string b) :: !l) done;
  List.iter (fun w -> if w <> "" then let q = String.sub w 1 (String.length w-1) in match w.[0] with 'A' -> l := A (Z.of_string q) :: !l | 'B' -> l := B (Z.of_string q) :: !l
     | c -> l := exp (K (match c with 'x' -> O | 'z' -> Z | _ -> T)) (int_of_string q) @ !l) (String.split_on_char ' ' (input_line c)); p, List.rev !l)
let ld n = if Sys.file_exists (n^".000") then load n else loadt n
(* neighbouring runs of one letter are one run *)
let rec canon = function A a::A c::l -> canon (A (Z.add a c)::l) | B a::B c::l -> canon (B (Z.add a c)::l) | x::l -> x::canon l | [] -> []
let hash l = let c = ref "" in List.iter (fun i -> c := Digest.string (!c ^ (match i with K x -> "K"^(match x with Z->"z"|O->"o"|T->"t"|_->"?") | A n -> "A"^Z.to_bits n | B n -> "B"^Z.to_bits n | U n -> "U"^Z.to_bits n))) l; Digest.to_hex !c
let items (((_,k0),ks),x) = A k0 :: its ks x
(* saved states of this program: NAME.000, NAME.001, ... of at most 128 MB, written under another name first; the last word is a digest of all numbers *)
let part_max = 1 lsl 27
let save name p (((m,k0),ks),x) =
  let i = ref 0 and n = ref 0 and oc = ref None in let nm j = Printf.sprintf "%s.%03d" name j in
  let shut () = match !oc with Some c -> flush c; Unix.fsync (Unix.descr_of_out_channel c); close_out c; oc := None; incr i | None -> () in
  let put s = let k = ref 0 and l = String.length s in while !k < l do
      let c = match !oc with Some c -> c | None -> let c = open_out_bin (nm !i ^ ".tmp") in oc := Some c; n := 0; c in
      let g = min (l - !k) (part_max - !n) in output_substring c s !k g; k := !k + g; n := !n + g; if !n = part_max then shut () done in
  let dg = ref "" in let w v = let b = Bytes.create 8 in Bytes.set_int64_le b 0 (Int64.of_int v); put (Bytes.unsafe_to_string b) in
  let z v = let b = Z.to_bits v in w (String.length b); put b; dg := Digest.string (!dg ^ Digest.string b) in
  put "PHASES01"; w p; z m; z k0; w (List.length ks); List.iter (fun (a,k) -> z a; z k) ks; w (List.length x);
  List.iter (fun i -> let t, v = (match i with K Z -> 0, Z.zero | K O -> 1, Z.zero | K T -> 2, Z.zero | K H -> 3, Z.zero | K F -> 4, Z.zero | A n -> 5, n | B n -> 6, n | U n -> 7, n | E _ -> failwith "save") in w t; z v) x;
  put !dg; shut (); for j = 0 to !i - 1 do Sys.rename (nm j ^ ".tmp") (nm j) done;
  let j = ref !i in while Sys.file_exists (nm !j) do Sys.remove (nm !j); incr j done
let restore name = base := name; part := 0; ic := None; if get 8 <> "PHASES01" then failwith "not a saved state";
  let dg = ref "" in let z () = let b = get (u ()) in dg := Digest.string (!dg ^ Digest.string b); zs b in
  let p = u () in let m = z () in let k0 = z () in let nk = u () in let l = ref [] in for _ = 1 to nk do let a = z () in let k = z () in l := (a,k) :: !l done;
  let nx = u () in let x = ref [] in
  for _ = 1 to nx do let t = u () in let v = z () in x := (match t with 0 -> K Z | 1 -> K O | 2 -> K T | 3 -> K H | 4 -> K F | 5 -> A v | 6 -> B v | 7 -> U v | _ -> failwith "item") :: !x done;
  if get 16 <> !dg then failwith "digest of the saved state"; p, (((m,k0),List.rev !l),List.rev !x)
let whole name s = let c = open_out (name^".tmp") in output_string c (s^"\n"); flush c; Unix.fsync (Unix.descr_of_out_channel c); close_out c; Sys.rename (name^".tmp") name
let term = ref false
let () =
  Sys.set_signal Sys.sigterm (Sys.Signal_handle (fun _ -> term := true));
  let env n d = try int_of_string (Sys.getenv n) with Not_found -> d in
  let t0 = Unix.gettimeofday () in let now () = Unix.gettimeofday () -. t0 in let a = Sys.argv in let two = Z.of_int 2 in
  Gc.set { (Gc.get ()) with Gc.space_overhead = 60; minor_heap_size = 1 lsl 20 };
  if a.(1) = "hash" then begin for i = 2 to Array.length a - 1 do let p, l = ld a.(i) in Printf.printf "%d %s\n%!" p (hash (canon l)); Gc.full_major () done; exit 0 end;
  let ck = Sys.getenv_opt "LR_CKPT" in let cn f = Option.get ck ^ "/" ^ f in
  let p, s = if ck <> None && Sys.file_exists (cn "state.000") then restore (cn "state") else
    if a.(1) = "blank" then (match goP max_int init with Cont (s,_) -> 2, s | _ -> failwith "start") else
    let p, l = ld a.(1) in (match l with A k :: x -> p, (((two,k),[]),x) | _ -> failwith "state") in
  let lim = int_of_string a.(2) in
  (* the phases to compare at: a file with lines "phase digest" *)
  let marks = if Array.length a < 4 then [] else let c = open_in a.(3) in let rec go l = match input_line c with s -> go (Scanf.sscanf s "%d %s" (fun p h -> p, h) :: l) | exception End_of_file -> l in go [] in
  let p = ref p and s = ref s and go = ref true and ts = ref 0. and tp = ref 0. and p0 = p in
  let seen = ref (if ck <> None && Sys.file_exists (cn "COMPARED") then (let c = open_in (cn "COMPARED") in let r = really_input_string c (in_channel_length c) in close_in c; String.trim r) else "") in
  let line w = let (((_,k0),ks),x) = !s in Printf.sprintf "phase %d, first block %d bits, %d large blocks, %d items at the end, %.1f phases/s %s" !p (Z.numbits k0) (List.length ks) (List.length x) (float (!p - p0) /. now ()) w in
  let commit w = if ck <> None then begin save (cn "state") !p !s; whole (cn "COMPARED") !seen; whole (cn "PROGRESS") (line w); whole (cn "COMMIT") (string_of_int !p) end in
  while !go do
    if !term then (commit "(saved)"; exit 5);
    if now () -. !ts > float (env "CKSEC" 1200) then (ts := now (); commit "(saved)"); if now () -. !tp > 60. then (tp := now (); print_endline (line ""); flush stdout);
    let next = List.fold_left (fun m (q,_) -> if q > !p then min m q else m) lim marks in let tn = max 1 (min 24 (next - !p)) in
    let bits = let (((_,k0),_),_) = !s in Z.numbits k0 in
    (match round tn 20000 max_int (Z.of_int (max 600 (bits / 60))) !s with
     | Cont (d,c) -> let q = !p in s := d; p := !p + Z.to_int c;
       (match d with (((m,_),_),_) when !p > q && Z.equal m two -> List.iter (fun (q,h) -> if q = !p then begin
          let r = Printf.sprintf "phase %d: %s" q (if h = hash (canon (items d)) then "same list" else "DIFFERENT LIST") in print_endline r; flush stdout; seen := !seen ^ (if !seen = "" then "" else "\n") ^ r end) marks | _ -> ());
       if !p >= lim then (go := false; commit "(target)")
     | HALT -> go := false; let r = Printf.sprintf "HALT in the phase after phase %d" !p in print_endline r; commit ("(" ^ r ^ ")"); if ck <> None then whole (cn "RESULT") r
     | STUCK -> go := false; print_endline "STUCK"; commit "(STUCK)"; exit 3) done;
  print_endline (line ""); Printf.printf "%.1f s\n" (now ())
