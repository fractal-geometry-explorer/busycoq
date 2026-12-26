(* The program of Run_1RB1RF_1LC0LA_Phases.v as OCaml, with N and Z as Zarith integers.
   Trusted: this mapping, the extraction, OCaml, Zarith and GMP, and three functions written by hand: combs (threads, C), halve and upd (they keep
   their last result). Each has the same definition in Coq; run_1RB1RF_1LC0LA_test.ml compares combs with it on random input.
     coqc -Q . BusyCoq Run_1RB1RF_1LC0LA.v; coqc -Q . BusyCoq Run_1RB1RF_1LC0LA_Phases.v; coqc -Q . BusyCoq Run_1RB1RF_1LC0LA_Extraction.v; rm -f run_1RB1RF_1LC0LA_x.mli
     ocamlfind ocamlopt -O3 -unsafe -package zarith,unix -ccopt "-O3 -I$(ocamlfind query zarith)" -linkpkg run_1RB1RF_1LC0LA_c.c \
       run_1RB1RF_1LC0LA_combs.ml run_1RB1RF_1LC0LA_x.ml run_1RB1RF_1LC0LA.ml -cclib -lpthread -o run_1RB1RF_1LC0LA
     ulimit -s unlimited
     ./run_1RB1RF_1LC0LA hash STATE ... > marks      digests of saved lists
     ./run_1RB1RF_1LC0LA blank 20000 marks           from blank tape, compared at the phases in marks (2 s)
     ./run_1RB1RF_1LC0LA STATE 4000000 marks         from a saved state of the C++ run *)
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
Extract Constant combs => "Run_1RB1RF_1LC0LA_combs.combs".
Extract Constant halve => "Run_1RB1RF_1LC0LA_combs.halve".
Extract Constant upd => "Run_1RB1RF_1LC0LA_combs.upd".
Extraction "run_1RB1RF_1LC0LA_x.ml" round goP enter init promo its.
