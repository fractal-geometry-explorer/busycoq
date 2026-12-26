(* the C sums against the definition, on random rows *)
let () = Random.self_init (); let big b = let b = Random.int (b+1) in Z.of_bits (String.init ((b+7)/8) (fun _ -> Char.chr (Random.int 256))) in
  let bad = ref 0 and tot = ref 0 in
  for t = 1 to 4000 do let n = 1 + Random.int 40 in let w = 1 + Random.int 63 in let mb = [|64;200;5000;70000|].(Random.int 4) in
    let ks = List.init n (fun _ -> Z.zero, big mb) in let cb = 1 + Random.int 63 in
    let sm b = let z = Z.extract (big 128) 0 (max 1 b) in if Random.bool () then z else Z.neg z in
    let rows = List.init (Random.int (n+3)) (fun _ -> sm (Random.int 66), List.init (Random.int 30) (fun j -> if j = 0 then Z.abs (sm cb) else sm cb)) in
    let rec dot cs ks = match cs, ks with c::cs, (_,k)::ks -> Z.add (Z.mul c (Z.shift_right k w)) (dot cs ks) | _ -> Z.zero in
    let rec pure rows ks = match rows, ks with (r,cs)::rows, _::t -> Z.add r (dot cs ks) :: pure rows t | _ -> [] in
    Run_1RB1RF_1LC0LA_combs.threads := 1 + Random.int 4; let a = pure rows ks and b = Run_1RB1RF_1LC0LA_combs.combs (Z.of_int w) rows ks in tot := !tot + List.length a; if not (List.length a = List.length b && List.for_all2 Z.equal a b) then incr bad done;
  Printf.printf "%d rows, bad cases: %d\n" !tot !bad
