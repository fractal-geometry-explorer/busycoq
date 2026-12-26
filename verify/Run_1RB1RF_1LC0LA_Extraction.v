(* The checked program of Run_1RB1RF_1LC0LA.v as OCaml, with N as Zarith integers (needs zarith; trusted: this mapping, the extraction, GMP).
     coqc -Q . BusyCoq Run_1RB1RF_1LC0LA.v && coqc -Q . BusyCoq Run_1RB1RF_1LC0LA_Extraction.v && rm -f run_1RB1RF_1LC0LA_x.mli
     ocamlfind ocamlopt -O3 -package zarith,unix -linkpkg run_1RB1RF_1LC0LA_x.ml run_1RB1RF_1LC0LA.ml -o run_1RB1RF_1LC0LA
     ./run_1RB1RF_1LC0LA blank 20000                       (4 s)
     ./run_1RB1RF_1LC0LA STATE 4000000 [STATE ...]         from a saved state of the C++ run, compared with later ones *)
From BusyCoq Require Import Run_1RB1RF_1LC0LA.
From Coq Require Import NArith.
Require Extraction. Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt.
Extract Constant N.div2 => "(fun n -> Z.shift_right n 1)".
Extract Constant N.odd => "Z.is_odd".
Extract Constant N.mul => "Z.mul".
Extract Constant N.add => "Z.add".
Extract Constant N.sub => "(fun a b -> if Z.leq a b then Z.zero else Z.sub a b)".
Extract Constant N.eqb => "Z.equal".
Extract Constant N.leb => "Z.leq".
Extract Constant N.div_eucl => "(fun a b -> Z.div_rem a b)".
Extraction "run_1RB1RF_1LC0LA_x.ml" next init.
