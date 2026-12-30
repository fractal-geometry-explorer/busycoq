(* Driver for the program extracted by Run_1RB1RF_1LC0LA_Extraction.v.
     run_1RB1RF_1LC0LA PHASES [FILE]     from blank tape, or from the state in FILE if it exists; saves to FILE every 20 minutes and at the end *)
module Q = Z
open Run_1RB1RF_1LC0LA_x
let () =
  Gc.set { (Gc.get ()) with Gc.space_overhead = 60 };
  let limit = int_of_string Sys.argv.(1) and file = if Array.length Sys.argv > 2 then Some Sys.argv.(2) else None in
  let start = match file with
    | Some f when Sys.file_exists f -> let c = open_in_bin f in let r : int * st = Marshal.from_channel c in close_in c; r
    | _ -> (match goP max_int init with Cont (s,_) -> 2, s | _ -> failwith "start") in
  let save p (s : st) = match file with None -> () | Some f ->
    let c = open_out_bin (f^".tmp") in Marshal.to_channel c (p,s) []; close_out c; Sys.rename (f^".tmp") f in
  let show p (((_,k),ks),_) = Printf.printf "phase %d: first block %d bits, %d large blocks\n%!" p (Q.numbits k) (List.length ks) in
  let rec go p s shown saved =
    let t = Sys.time () in
    let shown = if t -. shown > 60. then (show p s; t) else shown in
    let saved = if t -. saved > 1200. then (save p s; t) else saved in
    if p >= limit then (show p s; save p s) else
    let (((_,k),_),_) = s in
    match round (min 24 (limit-p)) 20000 max_int (Q.of_int (max 600 (Q.numbits k / 60))) s with
    | Cont (s,c) -> go (p + Q.to_int c) s shown saved
    | HALT -> show p s; save p s; Printf.printf "HALT in the phase after phase %d\n" p
    | STUCK -> save p s; print_endline "STUCK"; exit 3 in
  let p, s = start in go p s 0. 0.
