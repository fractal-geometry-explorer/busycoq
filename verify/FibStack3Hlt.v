From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require Import FibBig FibStack3 FibStack3Num FibStack3Rd FibStack3Rf FibStack3Tie FibStack3Ex FibStack3Fast FibStack3Chk.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** The first machine halts *)
(* cells for the logarithm of the size of a block modulo 6: from a log 2 + b log 3 + c on, the level and the parity *)
Definition cells := [(9,(-1),0,10,true); (0,(-1),13,10,true); ((-2),0,14,10,true); (1,0,10,10,true); (18,(-1),(-12),12,true); (9,(-1),1,10,true); (0,(-1),14,10,true); (4,0,6,11,true); ((-2),0,15,11,true); (6,(-1),6,12,true); (1,0,11,12,true); (0,(-1),15,12,true); ((-2),0,16,12,true); (15,(-1),(-6),14,false); (6,(-1),7,12,true); (1,0,12,12,true); (0,(-1),16,12,true); (3,(-1),12,14,false); ((-2),0,17,14,false); (24,(-1),(-18),15,false); (15,(-1),(-5),14,false); (6,(-1),8,15,false); (1,0,13,15,false); (0,(-1),17,15,false); (12,(-1),0,14,false); (3,(-1),13,15,false); ((-2),0,18,15,false); (1,0,14,15,false); (0,(-1),18,15,false); (21,(-1),(-12),17,true); (12,(-1),1,15,false); (3,(-1),14,17,true); ((-2),0,19,17,true); (1,0,15,17,true)].
Definition par := {| pP := 1728; pn := 880; pE := 16; pE' := 850; pg := Z.shiftl 3 878; px := 598; pp := 2313; prx := 20000; pcv := 5000; pcl := 5000 |}.
Definition t0 : xstB := let b := FibBig.ofz in (1,b 1,b 3,b 3,[b 4;b 4;b 12;b 26],b 46).
Lemma check0 : check par cells t0 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma doomed0 : Doomed [[0,4,[4;4;12],25]]%nat.
Proof.
  change (DM 0 4 [4;4;12] 25). apply z_up; try lia; [repeat constructor; lia|vm_compute; discriminate|].
  refine (DM_eq _ _ _ _ 1 3 [4;4;12;26] 48 _ eq_refl eq_refl eq_refl eq_refl).
  refine (eq_ind (vx t0) XD (check_ok par cells t0 _ check0) (1,1,3,3,[4;4;12;26],46) _); [|vm_compute; reflexivity].
  replace (vx t0) with ((1,1,3,3,[4;4;12;26],46):xst) by (vm_compute; reflexivity). unfold XI. repeat split; try lia. repeat constructor; lia.
Qed.
Theorem halt0 : halts tm c0.
Proof. exact (haltA doomed0). Qed.
Print Assumptions halt0.
