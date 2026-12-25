From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Several rounds at once, for states with N + 1 = sum + j *)
Definition DT m j r := DM m j r (sm r + j - 1).
Lemma DM_eq m j r N m' j' r' N' : DM m' j' r' N' -> m = m' -> j = j' -> r = r' -> N = N' -> DM m j r N.
Proof. now intros H -> -> -> ->. Qed.
Lemma cons_eq (a b:Z) l l' : a = b -> l = l' -> a::l = b::l'. Proof. congruence. Qed.
Ltac fin G := refine (DM_eq _ _ _ _ _ _ _ _ G _ _ _ _); cbn [List.app]; rewrite <-?app_assoc; cbn [List.app]; repeat first [reflexivity | apply cons_eq | apply (f_equal (List.app _))]; rewrite ?sm_app; cbn [fold_right]; rewrite ?sm_app; cbn [fold_right]; try lia.
Ltac rule R := apply R; try lia; try (pzs; fail); rewrite ?sm_app; cbn [fold_right]; rewrite ?sm_app; cbn [fold_right]; try lia.
Section Tie.
Variables (m : Z) (r : list Z).
Hypothesis (Hm : 0 <= m) (Hr : pz r).
Lemma sm_pz l : pz l -> 0 <= sm l. Proof. intro H. apply (sm_nat l H). Qed.
Ltac vs := pose proof (V_ge m); pose proof (V_ge (m+1)); pose proof (V_ge (m+2)); pose proof (V_rec m Hm); pose proof (V_rec1 m Hm); pose proof (V_pos m Hm); pose proof (sm_pz r Hr).
Lemma t_up j : V m + 2 <= j -> DT (m+1) (j - V m - 1) (r ++ [sm r + j]) -> DT m j r.
Proof. intros H G. unfold DT in *. vs. rule z_up. fin G. Qed.
Lemma t_climb j : 1 <= j < V (m+2) -> let b := 3 * sm r + j + V (m+2) - 2 in let c := 4 * sm r + 2 * j + V (m+2) + V (m+1) + 1 in
  DT (m+2) (j+2) (r ++ [b; c]) -> DT (m+2) j r.
Proof.
  intros H b c G. unfold DT in *. vs. destruct (Z.eq_dec (V (m+2)) (j+1)) as [E|E].
  - rule z_below. rule z_up. fin G.
  - rule z_down. rule z_up. rule z_up. fin G.
Qed.
Lemma t_eat a : 0 <= a -> let b := a + sm r + V (m+1) + V (m+2) + 2 in let c := sm r + b + a + V (m+1) + 2 in
  DT (m+2) (a+1) (r ++ [b; c]) -> DT (m+1) (V (m+1)) (a::r).
Proof. intros H b c G. unfold DT in *. vs. cbn [fold_right]. rule z_eat. rule z_up. rule z_up. fin G. Qed.
Lemma t_bump a : 0 <= a -> a + 2 <= V (m+2) -> let s := a + sm r in let b := s + V (m+1) + 1 in let c := 3 * (s + V (m+1)) + 3 * sm r + a + V (m+2) + 1 in
  let d := s + 1 + b + c + V (m+1) + 2 in DT (m+2) 1 (a+1 :: r ++ [b; c; d]) -> DT (m+1) (V (m+1) + 1) (a::r).
Proof. intros H H' s b c d G. unfold DT in *. vs. cbn [fold_right]. rule z_bump. rule z_up. rule z_up. fin G. Qed.
Lemma t_mid a : V (m+1) + 2 <= a -> a + 3 <= V (m+3) -> let s := a + sm r in let b := s + V m + 1 in let c := 2 * s + V m + 1 in
  let d := 6 * (s + V m) + 6 * sm r + 4 * a + V m + 5 in DT (m+1) 1 (a+1 :: r ++ [b; c; d]) -> DT m (V m + 1) (a::r).
Proof. intros H H' s b c d G. unfold DT in *. vs. cbn [fold_right]. rule z_mid. rule z_up. fin G. Qed.
End Tie.
Lemma t_upper m r a : 0 <= m -> pz r -> V (m+4) + 1 <= a -> a + 2 <= 2 * V (m+4) -> 3 <= V (m+2) -> let s := a + sm r in let w := V (m+1) in let b := s + w + 1 in let c := 2 * s + w + 1 in
  let d := 4 * s + 2 * w + 1 - V (m+2) in
  let N := 24 * s - 2 * a + 12 * w + 6 - 3 * V (m+2) in
  let t := s + 1 + b + c + d in
  let y := 2 * N + t + V (m+2) - 1 in let z := 2 * N + 2 * t + V (m+2) + w + 3 in
  DT (m+2) 3 (a+1 :: r ++ [b; c; d; y; z]) -> DT (m+1) (V (m+1) + 1) (a::r).
Proof.
  intros Hm Hr H H' H3 s w b c d N t y z G. unfold DT in *. pose proof (V_ge m); pose proof (V_ge (m+1)); pose proof (V_ge (m+2)); pose proof (V_rec m Hm); pose proof (V_rec1 m Hm); pose proof (sm_pz r Hr).
  cbn [fold_right]. pose proof (V_rec1 (m+1) ltac:(lia)) as R1. replace (m+1+3) with (m+4) in R1 by lia. replace (m+1+2) with (m+3) in R1 by lia. replace (m+1+1) with (m+2) in R1 by lia.
  rule z_upper; replace (m+1+3) with (m+4) by lia; replace (m+1+1) with (m+2) by lia; try lia. rule z_down. rule z_up. rule z_up. fin G.
Qed.
