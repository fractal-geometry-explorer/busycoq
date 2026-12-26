(* combs of Run_1RB1RF_1LC0LA_Phases.v: the same function, with the sums done in C (run_1RB1RF_1LC0LA_c.c) *)
external batch : int -> (Z.t * Z.t list) array -> Z.t array -> int -> int -> int -> Z.t option array = "combs_batch_b" "combs_batch"
let threads = ref 4
let time = ref 0.
let combs w rows ks =
  let t0 = Unix.gettimeofday () in
  let w = Z.to_int w in let ra = Array.of_list rows and ka = Array.of_list (List.map snd ks) in
  let n = min (Array.length ra) (Array.length ka) in
  let slow i = let r, cs = ra.(i) in let rec go j s = function c::cs when j < Array.length ka -> go (j+1) (Z.add s (Z.mul c (Z.shift_right ka.(j) w))) cs | _ -> s in go i r cs in
  let out = ref [] in let hi = ref n in let step = 1024 in
  while !hi > 0 do let lo = max 0 (!hi - step) in let a = batch w ra ka lo !hi !threads in
    for i = !hi - 1 downto lo do out := (match a.(i-lo) with Some z -> z | None -> slow i) :: !out done; hi := lo done; time := !time +. Unix.gettimeofday () -. t0; !out
(* halve and upd, with the last result kept: neighbouring blocks nearly always share the very same coefficient lists *)
let rec halve_ = function [] -> Some [] | c::l -> if Z.is_odd c then None else match halve_ l with Some l -> Some (Z.shift_right c 1::l) | None -> None
let hk = ref [] and hv = ref (Some [])
let halve l = if l == !hk then !hv else let r = halve_ l in hk := l; hv := r; r
let rec psub p q = match p, q with [], q -> List.map Z.neg q | p, [] -> p | x::p, y::q -> Z.sub x y :: psub p q
let uk = ref (Z.zero, [], []) and uv = ref []
let upd c h t = let c1, h1, t1 = !uk in if h == h1 && t == t1 && Z.equal c c1 then !uv else
  let r = psub (List.map (Z.mul c) h) (Z.zero::t) in uk := (c,h,t); uv := r; r
