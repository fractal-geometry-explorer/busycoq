(* Driver for the program extracted by Run_1RB1RF_1LC0LA_Extraction.v: counts phases and compares lists.
   A phase ends in mode R with nothing on the right and z B^3 o in front of the list.
   States: text (phase, number of blocks, "hex separator" lines, the end of the list) or the C++ engine's saved state NAME.000, NAME.001, ... *)
open Run_1RB1RF_1LC0LA_x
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
let () =
  let t0 = Unix.gettimeofday () in
  let a = Sys.argv in
  let p, c = if a.(1) = "blank" then 0, init else let p, l = ld a.(1) in p, ((Rm, K Z :: B b4 :: K O :: l), []) in
  let lim = int_of_string a.(2) in
  let after = Array.to_list (Array.sub a 3 (Array.length a-3)) |> List.map (fun n -> let p,l = ld n in p, n, hash (canon l)) in
  Gc.compact ();
  let ops = ref 0 and c = ref c and p = ref p and go = ref true in
  while !go do
    incr ops; 
    (match next !c with Go d -> c := d | Halt -> go := false; Printf.printf "HALT in the phase after phase %d\n" !p | Stuck -> go := false; print_endline "STUCK");
    (match !c with
     | ((Rm, K Z :: B n :: K O :: l), []) when !go && Z.equal n b4 -> incr p;
       List.iter (fun (q,n,h) -> if q = !p then Printf.printf "phase %d same list as %s: %b (%.0f s)\n%!" q n (h = hash (canon l)) (Unix.gettimeofday () -. t0)) after;
       if !p >= lim then go := false
     | _ -> ()) done;
  Printf.printf "phase %d, %d steps of the program, %.0f s\n" !p !ops (Unix.gettimeofday () -. t0)
