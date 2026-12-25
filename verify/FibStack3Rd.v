From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** What the counter does with the blocks in front, whatever is behind them *)
Definition RD m x l := forall z N, pz z -> 0 <= N -> DM m x (l++z) N.
Lemma V_S m : 0 <= m -> V m <= V (m+1).
Proof. intro H. unfold V. pose proof (v_le (Z.to_nat m)). replace (Z.to_nat (m+1)) with (S (Z.to_nat m)) by lia. lia. Qed.
Lemma V_pos m : 0 <= m -> 1 <= V (m+1).
Proof. intro H. unfold V. replace (Z.to_nat (m+1)) with (S (Z.to_nat m)) by lia. pose proof (v_pos (Z.to_nat m)). lia. Qed.
Ltac pzs := repeat first [assumption | apply Forall_nil | apply Forall_cons | apply Forall_app; split]; try lia.
Lemma RD_eq m x l m' x' : m = m' -> x = x' -> RD m x l -> RD m' x' l. Proof. now intros -> ->. Qed.
Section One.
Variables (m x a : Z) (l : list Z).
Hypothesis (Hm : 0 <= m) (Hx : 0 <= x) (Ha : 0 <= a) (Hl : pz l).
Let V0 := V_ge m. Let R0 := V_rec m Hm. Let R1 := V_rec1 m Hm. Let S0 := V_S m Hm. Let V1 := V_ge (m+1).
Ltac go rule := intros z N Hz HN; pose proof (proj2 (sm_nat (l++z) ltac:(pzs))); cbn [List.app]; apply rule; pzs;
  repeat (rewrite <-?app_assoc; cbn [List.app]);
  match goal with G : RD ?m ?x _ |- DM ?m ?x (?a::?l++?z++?w) ?N => apply (G (z++w) N) | G : RD ?m ?x _ |- DM ?m ?x (?l++?z++?w) ?N => apply (G (z++w) N)
   | G : RD ?m ?x _ |- DM ?m ?x (?l++?z) ?N => apply (G z N) end; pzs.
Lemma r_up : V m + 2 <= x -> RD (m+1) (x - V m - 1) l -> RD m x l.
Proof. intros H G. go z_up. Qed.
Lemma r_down : x + 2 <= V (m+2) -> RD m (V (m+2) + x + 2) l -> RD (m+2) x l.
Proof. intros H G. go z_down. Qed.
Lemma r_below : V (m+2) = x + 1 -> RD (m+1) (2 * V (m+2) - V m) l -> RD (m+2) x l.
Proof. intros H G. go z_below. Qed.
Lemma r_eat : RD m (V (m+2) + 1 + a) l -> RD (m+1) (V (m+1)) (a::l).
Proof. intros G. go z_eat. Qed.
Lemma r_bump : a + 2 <= V (m+2) -> RD m (V (m+2) + 1) (a+1::l) -> RD (m+1) (V (m+1) + 1) (a::l).
Proof. intros H G. go z_bump. Qed.
Lemma r_mid : V (m+1) + 2 <= a -> a + 3 <= V (m+3) -> RD m (V m + 2) (a+1::l) -> RD m (V m + 1) (a::l).
Proof. intros H H' G. go z_mid. Qed.
Lemma r_upper : V (m+3) + 1 <= a -> a + 2 <= 2 * V (m+3) -> RD (m+1) 1 (a+1::l) -> RD m (V m + 1) (a::l).
Proof. intros H H' G. go z_upper. Qed.
Lemma r_fatal : 2 * V (m+4) <= a -> RD (m+1) (V (m+1) + 1) (a::l).
Proof. intros H z N Hz HN. apply z_fatal; pzs. Qed.
End One.
Ltac vs m Hm := pose proof (V_ge m); pose proof (V_rec m Hm); pose proof (V_rec1 m Hm); pose proof (V_S m Hm);
  replace (m+1+1) with (m+2) in * by lia; replace (m+1+2) with (m+3) in * by lia; replace (m+1+3) with (m+4) in * by lia.
Section Many.
Variables (m a : Z) (l : list Z).
Hypothesis (Hm : 0 <= m) (Ha : 0 <= a) (Hl : pz l).
Ltac ap r := apply r; try lia; try (pzs; fail).
Ltac up := ap r_up; try (vs m Hm; lia); try replace (m+1+1) with (m+2) by lia.
Ltac end_ G := eapply RD_eq; [| |exact G]; vs m Hm; lia.
Lemma r_turn x : 1 <= x -> x + 1 <= V (m+2) -> RD (m+2) (x+2) l -> RD (m+2) x l.
Proof.
  intros H H' G. vs m Hm. destruct (Z.eq_dec (x+1) (V (m+2))) as [E|E].
  - ap r_below. up. end_ G.
  - ap r_down. up. up. end_ G.
Qed.
(* below its level the counter climbs to the level or one more *)
Lemma r_climb x : 1 <= x <= V (m+2) -> RD (m+2) (if eqb (Z.odd x) (Z.odd (V (m+2))) then V (m+2) else V (m+2) + 1) l -> RD (m+2) x l.
Proof.
  intros H G. remember (Z.to_nat (V (m+2) - x)) as k eqn:Ek. revert x H G Ek.
  induction k as [k IH] using (well_founded_induction Wf_nat.lt_wf). intros x H G ->.
  destruct (Z.eq_dec x (V (m+2))) as [E|E]; [rewrite E in *; now rewrite eqb_reflx in G|].
  assert (P : Z.odd (x+2) = Z.odd x) by (rewrite Z.odd_add; cbn; apply xorb_false_r).
  apply r_turn; [lia|lia|]. destruct (Z.eq_dec (x+1) (V (m+2))) as [E'|E'].
  - rewrite <-E', Z.odd_add in G. replace (eqb _ _) with false in G by (now destruct (Z.odd x)). end_ G.
  - apply (IH (Z.to_nat (V (m+2) - (x+2)))); [lia|lia| |reflexivity]. now rewrite P.
Qed.
Lemma r_eats : RD (m+2) (a+1) l -> RD (m+1) (V (m+1)) (a::l).
Proof. intro G. ap r_eat. pose proof (V_ge (m+2)). up. up. end_ G. Qed.
Definition ok_size m a := a + 2 <= V (m+1) \/ (V (m+1) + 2 <= a /\ a + 3 <= V (m+3)) \/ (V (m+3) + 1 <= a /\ a + 2 <= 2 * V (m+3)).
Lemma r_zero : ok_size (m+1) a -> RD (m+2) 1 (a+1::l) -> RD (m+1) (V (m+1) + 1) (a::l).
Proof.
  intros O G. vs m Hm. unfold ok_size in O. replace (m+1+1) with (m+2) in O by lia. replace (m+1+3) with (m+4) in O by lia. destruct O as [O|O]; [|destruct O as [O|O] ].
  - ap r_bump. up. up. end_ G.
  - ap r_mid; try (vs m Hm; lia). up. end_ G.
  - ap r_upper; try (vs m Hm; lia). end_ G.
Qed.
End Many.

(** ** Sizes *)
Open Scope O_scope. Open Scope Z_scope.
Lemma V_φ l : 0 <= l -> snd (pw φ (Z.to_nat (l+3))) = V l + 2.
Proof.
  intro H. unfold V. replace (Z.to_nat (l+3)) with (S (S (S (Z.to_nat l)))) by lia. generalize (Z.to_nat l) as n. clear. intro n.
  enough (G : snd (pw φ (S (S (S n)))) = Z.of_nat (v n) + 2 /\ snd (pw φ (S (S (S (S n))))) = Z.of_nat (v (S n)) + 2) by apply G.
  induction n as [|n [IH1 IH2] ]; [split; reflexivity|]. split; [exact IH2|]. rewrite v_SS.
  set (x := pw φ (S (S (S n)))) in *. change (pw φ (S (S (S (S (S n)))))) with (φ * (φ * x))%O.
  change (pw φ (S (S (S (S n))))) with (φ * x)%O in IH2. destruct x as [p q]. unfold omul in *. cbn [fst snd] in *. lia.
Qed.
Lemma two_φ k : (#(2 ^ Z.of_nat k) <= pw φ (2*k))%O.
Proof.
  rewrite pw_mul, <-pw_ofz. apply ole_pw; [nn|]. exists 1%nat. split; cbn; lia.
Qed.
Section Size.
Variables (P E : Z).
Let D := 2^P. Let e := 2^(P-E). Let Dn := (2^Z.to_nat P)%nat.
Definition Lw A r := (pw φ (Z.to_nat r) <= pw A Dn)%O.
Definition Uw A r := (pw A Dn <= pw φ (Z.to_nat r))%O.
Hypothesis (HE : 0 <= E <= P).
Lemma lev_big c l : 1 <= c -> 2*E + 40 <= l -> (#(200 * Z.of_nat (2^Z.to_nat E)) <= #c * pw φ (Z.to_nat (l+3)))%O.
Proof.
  intros Hc H. apply (ole_trans _ (#1 * #(2 ^ Z.of_nat (Z.to_nat E + 8)))%O).
  - rewrite <-ofz_mul. apply ole_ofz. rewrite Nat2Z.inj_add, Z.pow_add_r, Nat2Z.inj_pow by lia. change (Z.of_nat 2) with 2. lia.
  - apply ole_mul; [nn|nn|now apply ole_ofz|]. eapply ole_trans; [apply two_φ|apply ole_φ; lia].
Qed.
Lemma Dn_eq : Dn = (2^Z.to_nat E * 2^Z.to_nat (P-E))%nat.
Proof. unfold Dn. rewrite <-Nat.pow_add_r. f_equal. lia. Qed.
Lemma toD : Z.to_nat D = Dn. Proof. unfold D, Dn. rewrite <-(Z2Nat.id P) at 1 by lia. rewrite <-(Nat2Z.id (2 ^ _)). f_equal. now rewrite Nat2Z.inj_pow. Qed.
Lemma toe : Z.to_nat e = (2^Z.to_nat (P-E))%nat. Proof. unfold e. rewrite <-(Z2Nat.id (P-E)) at 1 by lia. rewrite <-(Nat2Z.id (2 ^ _)). f_equal. now rewrite Nat2Z.inj_pow. Qed.
Variables (c T l a x : Z).
Hypothesis (Hc : c = 1 \/ c = 2) (HT : 0 <= T) (Hl : 2*E + 40 <= l) (Ha : 0 < a).
Lemma lvl_pw : pw (#c * pw φ (Z.to_nat (l+3))) Dn = (pw #c Dn * pw φ (Z.to_nat ((l+3)*D)))%O.
Proof. rewrite pw_dist, <-pw_mul, Z2Nat.inj_mul, toD; [reflexivity|lia|unfold D; lia]. Qed.
Let k := Z.to_nat (l+3).
Lemma nn_s5a z : 0 <= z -> nn (s5 * #z)%O.
Proof. intro H. apply nn_mul; [exists 3%nat; split; cbn; lia|apply nn_ofz, H]. Qed.
Lemma D_e : 0 < e <= D. Proof. unfold D, e. split; [lia|]. apply Z.pow_le_mono_r; lia. Qed.
Let Vk : snd (pw φ k) = V l + 2. Proof. apply V_φ. lia. Qed.
Let nk : (2 <= k)%nat. Proof. unfold k. lia. Qed.
Let pow_pos n : (1 <= 2^n)%nat. Proof. apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia. Qed.
Lemma lt_lev : Uw (s5 * #a) x -> x + e <= (l+3)*D + T -> Lw #c T -> a + 10 <= c * V l.
Proof.
  intros U H L. pose proof D_e. destruct (Z.le_gt_cases (a+10) (c * V l)) as [|G]; [assumption|exfalso].
  apply (below c k (2^Z.to_nat E) (2^Z.to_nat (P-E)) ltac:(lia) ltac:(apply pow_pos) (lev_big c l ltac:(lia) Hl) ltac:(apply pow_pos) (s5 * #a)%O); rewrite <-?Dn_eq.
  - unfold k. rewrite lvl_pw, <-toe. apply (ole_trans _ (pw φ (Z.to_nat x) * pw φ (Z.to_nat e))%O).
    + apply ole_mul; [apply nn_pw, nn_s5a; lia|nn|exact U|apply ole_refl].
    + rewrite <-pw_add. apply (ole_trans _ (pw φ (Z.to_nat T + Z.to_nat ((l+3)*D)))); [apply ole_φ; nia|].
      rewrite pw_add. apply ole_mul; [nn|nn|exact L|apply ole_refl].
  - destruct (near k nk) as [_ B]. rewrite Vk in B. unfold ole in *.
    replace (s5 * #a - (#c * pw φ k - #40))%O with (#c * (s5 * #(V l + 2) + #1 - pw φ k) + s5 * #(a - c*(V l + 2) + 13) + (#(2-c) + (51,-26)))%O.
    + repeat apply nn_add; [apply nn_mul; [apply nn_ofz; lia|exact B]|apply nn_s5a; nia|apply nn_ofz; lia|exists 8%nat; split; cbn; lia].
    + replace (51,-26) with (#38 - s5 * #13)%O by reflexivity. repeat (rewrite ?ofz_add, ?ofz_sub, ?ofz_mul). ring.
Qed.
Lemma gt_lev : Lw (s5 * #a) x -> (l+3)*D + T + e <= x -> Uw #c T -> c * V l + 10 <= a.
Proof.
  intros U H L. pose proof D_e. destruct (Z.le_gt_cases (c * V l + 10) a) as [|G]; [assumption|exfalso].
  apply (above c k (2^Z.to_nat E) (2^Z.to_nat (P-E)) ltac:(lia) ltac:(apply pow_pos) (lev_big c l ltac:(lia) Hl) ltac:(apply pow_pos) (s5 * #a)%O); rewrite <-?Dn_eq.
  - apply nn_s5a. lia.
  - unfold k. rewrite lvl_pw, <-toe. apply (ole_trans _ (pw φ (Z.to_nat x))); [|exact U].
    apply (ole_trans _ (pw φ (Z.to_nat T + Z.to_nat ((l+3)*D) + Z.to_nat e))); [|apply ole_φ; nia].
    rewrite !pw_add. apply ole_mul; [nn|nn| |apply ole_refl]. apply ole_mul; [nn|nn|exact L|apply ole_refl].
  - destruct (near k nk) as [B _]. rewrite Vk in B. unfold ole in *.
    replace (#c * pw φ k + #40 - s5 * #a)%O with (#c * (pw φ k + #1 - s5 * #(V l + 2)) + s5 * #(c*(V l + 2) + 7 - a) + (#(2-c) + (45,-14)))%O.
    + repeat apply nn_add; [apply nn_mul; [apply nn_ofz; lia|exact B]|apply nn_s5a; nia|apply nn_ofz; lia|exists 8%nat; split; cbn; lia].
    + replace (45,-14) with (#38 - s5 * #7)%O by reflexivity. repeat (rewrite ?ofz_add, ?ofz_sub, ?ofz_mul). ring.
Qed.
End Size.
