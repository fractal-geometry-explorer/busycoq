From BusyCoq Require Import FibStack3.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** The rounds on integers *)
Definition V m := Z.of_nat (v (Z.to_nat m)).
Definition DM m j r N := Doomed (Z.to_nat m, Z.to_nat j, map Z.to_nat r, Z.to_nat N).
Notation sm := (fold_right Z.add 0).
Notation pz := (Forall (Z.le 0)).
Lemma V_rec m : 0 <= m -> V (m+2) = V (m+1) + V m + 2.
Proof. intro H. unfold V. replace (Z.to_nat (m+2)) with (S (S (Z.to_nat m))) by lia. replace (Z.to_nat (m+1)) with (S (Z.to_nat m)) by lia. rewrite v_SS. lia. Qed.
Lemma V_ge m : 0 <= V m. Proof. unfold V. lia. Qed.
Lemma sm_nat r : pz r -> list_sum (map Z.to_nat r) = Z.to_nat (sm r) /\ 0 <= sm r.
Proof. induction 1 as [|a r Ha Hr IH]; [split; reflexivity|]. cbn [map fold_right]. rewrite sum_cons. destruct IH as [-> ?]. lia. Qed.
Lemma sm_app r s : sm (r++s) = sm r + sm s.
Proof. induction r; cbn [fold_right List.app]; lia. Qed.
Lemma V_nat m k : 0 <= m -> v (k + Z.to_nat m) = Z.to_nat (V (m + Z.of_nat k)).
Proof. intro H. unfold V. rewrite Nat2Z.id. f_equal. lia. Qed.
Ltac norm := repeat match goal with H : pz ?r |- context[list_sum (map Z.to_nat ?r)] => rewrite (proj1 (sm_nat r H)) end.
(* apply a round of Next *)
Ltac round H n := unfold DM in *; eapply d_next; [|exact H]; apply n.
Lemma z_eq a b c d a' b' c' d' : a = a' -> b = b' -> c = c' -> d = d' -> (a:nat,b:nat,c:list nat,d:nat) = (a',b',c',d').
Proof. congruence. Qed.
Lemma V_rec1 m : 0 <= m -> V (m+3) = V (m+2) + V (m+1) + 2.
Proof. intro Hm. pose proof (V_rec (m+1) ltac:(lia)) as H. replace (m+1+2) with (m+3) in H by lia. replace (m+1+1) with (m+2) in H by lia. exact H. Qed.
Lemma Next_eq s t s' t' : Next s t -> s' = s -> t' = t -> Next s' t'.
Proof. now intros H -> ->. Qed.
Section Rules.
Variables (m j a N : Z) (r : list Z).
Hypothesis (Hm : 0 <= m) (Hj : 0 <= j) (Ha : 0 <= a) (HN : 0 <= N) (Hr : pz r).
Let E := proj1 (sm_nat r Hr). Let E0 := proj2 (sm_nat r Hr).
Let V0 := V_ge m. Let V1 := V_ge (m+1). Let R0 := V_rec m Hm. Let R1 := V_rec1 m Hm.
Let N0 : v (Z.to_nat m) = Z.to_nat (V m). Proof. unfold V. now rewrite Nat2Z.id. Qed.
Let N1 : v (S (Z.to_nat m)) = Z.to_nat (V (m+1)). Proof. unfold V. rewrite Nat2Z.id. f_equal. lia. Qed.
Let N2 : v (S (S (Z.to_nat m))) = Z.to_nat (V (m+2)). Proof. unfold V. rewrite Nat2Z.id. f_equal. lia. Qed.
Let N3' : v (S (S (S (Z.to_nat m)))) = Z.to_nat (V (m+3)). Proof. unfold V. rewrite Nat2Z.id. f_equal. lia. Qed.
Ltac go G rule := unfold DM in *; eapply d_next; [|exact G];
  eapply Next_eq; [apply rule|..];
  cbn [map]; rewrite ?map_app, ?sm_app in *; cbn [map fold_right] in *; try (apply z_eq);
  rewrite ?N0, ?N1, ?N2, ?N3', ?list_sum_app, ?E in *; unfold FibStack3.N3; rewrite ?N0, ?N1, ?N2, ?N3', ?list_sum_app, ?E in *; rewrite <-?app_assoc; cbn [List.app]; rewrite ?sum_cons; change (list_sum []) with 0%nat; try lia; try solve [repeat (f_equal; try lia)].
Lemma z_up : V m + 2 <= j -> DM (m+1) (j - V m - 1) (r++[N+1]) (N + j - V m - 1 + sm r) -> DM m j r N.
Proof.
  intros H G. go G (n_up (Z.to_nat m) (Z.to_nat (j - V m - 2)) (map Z.to_nat r) (Z.to_nat N)).
Qed.
(* from m+2 the level goes to m or m+1 *)
Lemma z_down : j + 2 <= V (m+2) -> DM m (V (m+2) + j + 2) r (2*N + sm r + V (m+2) - j - 1) -> DM (m+2) j r N.
Proof.
  intros H G. replace (Z.to_nat (m+2)) with (S (S (Z.to_nat m))) in * by lia. go G (n_down (Z.to_nat m) (Z.to_nat j) (Z.to_nat (V (m+2) - j - 2)) (map Z.to_nat r) (Z.to_nat N)).
Qed.
Lemma z_below : V (m+2) = j + 1 -> DM (m+1) (2 * V (m+2) - V m) (r++[2*N+1+sm r]) (2*N + 2 * sm r + 2 * V (m+2) - V m) -> DM (m+2) j r N.
Proof.
  intros H G. go G (n_below (Z.to_nat m) (Z.to_nat j) (Z.to_nat (2*V (m+2) - V m - 1)) (map Z.to_nat r) (Z.to_nat N)).
Qed.
Lemma z_eat : DM m (V (m+2) + 1 + a) r (N + V (m+2) + 2) -> DM (m+1) (V (m+1)) (a::r) N.
Proof. intro G. go G (n_eat (Z.to_nat m) (Z.to_nat a) (map Z.to_nat r) (Z.to_nat N)). Qed.
Lemma z_bump : a + 2 <= V (m+2) -> DM m (V (m+2) + 1) (a+1::r++[N+1]) (3*N + 3*sm r + a + V (m+2)) -> DM (m+1) (V (m+1) + 1) (a::r) N.
Proof. intros H G. go G (n_bump (Z.to_nat m) (Z.to_nat a) (Z.to_nat (V (m+2) - a - 2)) (map Z.to_nat r) (Z.to_nat N)). Qed.
Lemma z_mid : V (m+1) + 2 <= a -> a + 3 <= V (m+3) -> DM m (V m + 2) (a+1::r++[N+1;N+a+sm r+1]) (6*N + 6*sm r + 4*a + V m + 4) -> DM m (V m + 1) (a::r) N.
Proof. intros H H' G. go G (n_mid (Z.to_nat m) (Z.to_nat a) (map Z.to_nat r) (Z.to_nat N)). Qed.
Lemma z_upper : V (m+3) + 1 <= a -> a + 2 <= 2 * V (m+3) ->
  DM (m+1) 1 (a+1::r++[N+1; N+a+sm r+1; 2*N+2*sm r+2*a+1-V (m+1)])
    (2*(4*N + 4*sm r + 4*a + 2 - V (m+3) - V (m+1)) + 1 + (sm r + 4*N + 3*sm r + 3*a + 3 - V (m+1)) + 2 * V (m+3) - a - 2) -> DM m (V m + 1) (a::r) N.
Proof. intros H H' G. go G (n_upper (Z.to_nat m) (Z.to_nat (a - V (m+3) - 1)) (Z.to_nat a) (map Z.to_nat r) (Z.to_nat N)). Qed.
Lemma z_fatal :  2 * V (m+4) <= a -> DM (m+1) (V (m+1) + 1) (a::r) N.
Proof.
  intro H. unfold DM. apply d_fatal.
  assert (N4 : v (S (S (S (S (Z.to_nat m))))) = Z.to_nat (V (m+4))) by (unfold V; rewrite Nat2Z.id; f_equal; lia).
  pose proof (fatal_ (Z.to_nat m) (Z.to_nat (a - 2 * V (m+4))) (map Z.to_nat r) (Z.to_nat N)) as F. pose proof (V_ge (m+4)).
  rewrite N1, N4 in F. cbn [map]. replace (Z.to_nat (m+1)) with (S (Z.to_nat m)) by lia.
  replace (Z.to_nat (V (m+1) + 1)) with (Z.to_nat (V (m+1)) + 1)%nat by lia.
  replace (Z.to_nat a) with (2 * Z.to_nat (V (m+4)) + Z.to_nat (a - 2 * V (m+4)))%nat by lia. exact F.
Qed.
End Rules.
