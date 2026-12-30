(* The program of Run_1RB1RF_1LC0LA_Phases.v as OCaml, with N and Z as Zarith integers.
   Trusted: this mapping, the extraction, OCaml, Zarith and GMP.

     for f in Run_1RB1RF_1LC0LA Run_1RB1RF_1LC0LA_Phases Run_1RB1RF_1LC0LA_Extraction; do coqc -Q . BusyCoq $f.v; done
     rm -f run_1RB1RF_1LC0LA_x.mli
     ocamlfind ocamlopt -O3 -package zarith -linkpkg run_1RB1RF_1LC0LA_x.ml run_1RB1RF_1LC0LA.ml -o run_1RB1RF_1LC0LA
     ulimit -s unlimited; ./run_1RB1RF_1LC0LA 60000 state       (under a minute)

   The full run from blank tape (23 hours on 4 cores, 26 and 27 December 2026) answered HALT in the phase after phase 3,249,997. It used a faster
   build, with three functions written by hand in place of the extracted ones, which are trusted too for that run: combs (C, threads), and halve and
   upd (they keep their last result). Sources: github.com/fractal-geometry-explorer/busycoq, commit 4d10159. The plain build here was run
   from blank tape to phase 60,000, and from the saved state after phase 3,249,997 to HALT; the whole run would take it weeks. *)
From BusyCoq Require Import Run_1RB1RF_1LC0LA Run_1RB1RF_1LC0LA_Phases.
From Coq Require Import NArith ZArith.
Require Extraction. Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt.
Extract Constant N.div2 => "(fun n -> Z.shift_right n 1)".
Extract Constant N.odd => "Z.is_odd".
Extract Constant N.mul => "Z.mul".
Extract Constant N.add => "Z.add".
Extract Constant N.sub => "(fun a b -> if Z.leq a b then Z.zero else Z.sub a b)".
Extract Constant N.eqb => "Z.equal".
Extract Constant N.leb => "Z.leq".
Extract Constant N.div_eucl => "(fun a b -> Z.div_rem a b)".
Extract Constant Z.div2 => "(fun n -> Z.shift_right n 1)".
Extract Constant Z.odd => "Z.is_odd".
Extract Constant Z.shiftr => "(fun a n -> Z.shift_right a (Z.to_int n))".
Extract Constant Z.shiftl => "(fun a n -> Z.shift_left a (Z.to_int n))".
Extract Constant Z.land => "Z.logand".
Extract Constant Z.log2 => "(fun n -> if Z.sign n <= 0 then Z.zero else Z.of_int (Z.numbits n - 1))".
Extract Constant Z.div_eucl => "(fun a b -> Z.ediv_rem a b)".
Extraction "run_1RB1RF_1LC0LA_x.ml" round goP init.
