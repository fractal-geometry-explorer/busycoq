From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require Import FibBig FibStack3 FibStack3Num FibStack3Rd FibStack3Rf FibStack3Tie FibStack3Ex FibStack3Chk FibStack3Hlt.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** The second machine halts (this takes about 40 minutes) *)
Definition par1 := {| pP := 26028; pn := N.to_nat 13000; pE := 20; pE' := 12960; pg := Z.shiftl 3 13068; px := N.to_nat 8086; pp := N.to_nat 37223; prx := N.to_nat 100000; pcv := N.to_nat 150000; pcl := N.to_nat 20000 |}.
Definition t1 : xstB := (1,bz 1,bz 3,bz 1,[bz 4;bz 4;bz 12],bz 20).
Lemma check1 : check par1 cells t1 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma doomed1 : Doomed [[0,2,[4;4],11]]%nat.
Proof.
  change (DM 0 2 [4;4] 11). apply z_up; try lia; [repeat constructor; lia|vm_compute; discriminate|].
  refine (DM_eq _ _ _ _ 1 1 [4;4;12] 20 _ eq_refl eq_refl eq_refl eq_refl).
  refine (eq_ind (vx t1) XD (check_ok par1 cells t1 _ check1) (1,1,3,1,[4;4;12],20) _); [|vm_compute; reflexivity].
  replace (vx t1) with ((1,1,3,1,[4;4;12],20):xst) by (vm_compute; reflexivity). unfold XI. repeat split; try lia. repeat constructor; lia.
Qed.
Theorem halt1' : halts tm1 c0.
Proof. exact (halt1 doomed1). Qed.
Print Assumptions halt1'.
