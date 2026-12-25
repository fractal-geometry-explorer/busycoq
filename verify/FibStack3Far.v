From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd FibStack3Rf FibStack3Seg.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Many pairs of blocks at once *)
Lemma pv_shift m u : pv (m + 3*u) = pv m.
Proof. unfold pv. now rewrite Z.mul_comm, Z.mod_add by lia. Qed.
Lemma pv_3 m : pv m = true -> pv (m+1) = false -> pv (m+2) = true.
Proof. unfold pv. rewrite !negb_true_iff, negb_false_iff, !Z.eqb_neq, Z.eqb_eq. intros A B C. pose proof (Z.div_mod (m+1) 3 ltac:(lia)). pose proof (Z.div_mod (m+2) 3 ltac:(lia)). lia. Qed.
Lemma pv_3' m : pv m = false -> pv (m+1) = true.
Proof. unfold pv. rewrite !negb_true_iff, negb_false_iff, !Z.eqb_neq, Z.eqb_eq. intros A C. pose proof (Z.div_mod m 3 ltac:(lia)). pose proof (Z.div_mod (m+1) 3 ltac:(lia)). lia. Qed.
Lemma pv_3'' m : pv (m+1) = false -> pv (m+2) = true.
Proof. intro H. replace (m+2) with (m+1+1) by lia. now apply pv_3'. Qed.
Ltac bools := rewrite ?andb_true_iff, ?orb_true_iff, ?andb_false_iff, ?orb_false_iff, ?Z.leb_le, ?Z.leb_gt, ?Z.eqb_eq, ?Z.eqb_neq, ?Z.ltb_lt, ?Z.ltb_ge in *.

Section Big.
Variables (C : Con) (lo hi E e G0 : Z).
Hypothesis (H : Ok C lo hi) (HE : 0 <= E <= cP C) (He : e = 2^(cP C - E)) (HG : 2*E + 40 <= G0).
Hypothesis (B12 : b1 C <= b2 C) (T12 : t1 C <= t2 C) (H12 : h1 C <= h2 C) (H22 : h2 C <= 2 * t2 C).
Notation D := (cD C).
Notation Go' := (Go lo hi G0).
Notation Cl' := (Cl lo hi).
Lemma e_pos : 0 < e. Proof. subst e. apply Z.pow_pos_nonneg; lia. Qed.
Lemma D_pos : 0 < D. Proof. rewrite (oD _ _ _ H). apply Z.pow_pos_nonneg; [lia|apply (oP _ _ _ H)]. Qed.

(** *** Blocks below the counter's level *)
Definition far m p q := if eqb p (pv m) then (m+1, negb q) else if pv (m+1) then (m+2, q) else (m+3, negb q).
Lemma far_rd m p i0 q i : snd i0 + e <= D * m -> snd i + e <= D * m -> rd C e m p i0 q i = Some (far m p q).
Proof.
  intros A B. pose proof D_pos. destruct i0 as [i1 i2], i as [j1 j2]. cbn [snd] in *. unfold rd, ups, far.
  replace (i2 + e <=? D * m) with true by (symmetry; bools; lia). cbn [zeros]. destruct (eqb p (pv m)); [reflexivity|].
  assert (F : forall x, 0 <= x -> fine C e (m+x) (j1,j2) = true) by (intros x Hx; unfold fine; bools; left; left; nia).
  rewrite <-(Z.add_0_r m) at 1. rewrite F by lia. destruct (pv (m+1)) eqn:Q; cbn [eqb]; [now rewrite negb_involutive, <-Z.add_assoc|].
  rewrite F by lia. replace (m+1+1) with (m+2) by lia. rewrite (pv_3'' _ Q). cbn [eqb]. now rewrite negb_involutive, <-Z.add_assoc.
Qed.
Fixpoint farN n m p q := match n with O => (m,p) | S n => let (m,p) := far m p q in farN n m p q end.
Lemma far_ge m p q : m < fst (far m p q). Proof. unfold far. destruct (eqb p (pv m)), (pv (m+1)); cbn; lia. Qed.
Lemma farN_ge n q : forall m p, m <= fst (farN n m p q).
Proof. induction n as [|n IH]; intros m p; cbn [farN]; [cbn; lia|]. pose proof (far_ge m p q). destruct (far m p q) as [m1 p1]. cbn [fst] in *. specialize (IH m1 p1). lia. Qed.
Lemma farN_shift n q u : forall m p, farN n (m+3*u) p q = (fst (farN n m p q) + 3*u, snd (farN n m p q)).
Proof.
  induction n as [|n IH]; intros m p; [reflexivity|]. cbn [farN].
  replace (far (m+3*u) p q) with (fst (far m p q) + 3*u, snd (far m p q)); [destruct (far m p q); apply IH|].
  unfold far. replace (m+3*u+1) with (m+1+3*u) by lia. rewrite !pv_shift. destruct (eqb p (pv m)), (pv (m+1)); cbn [fst snd]; f_equal; lia.
Qed.
Lemma farN_add a q : forall b m p, farN (a+b) m p q = let (m,p) := farN a m p q in farN b m p q.
Proof. induction a as [|a IH]; intros b m p; [reflexivity|]. cbn [farN Nat.add]. destruct (far m p q). apply IH. Qed.
Lemma far_pairs q M : forall n m p i, G0 <= m -> 1 <= i -> M <= m -> snd (iv C F1 (i + 3 * Z.of_nat n)) + e <= D * M ->
  let (m',p') := farN (2*n) m p q in Go' (m,p,F1,i-1) (Cl' q i n) (m',p',F1,i+3*Z.of_nat n-1).
Proof.
  pose proof D_pos. pose proof (ot2 _ _ _ H). induction n as [|n IH]; intros m p i Hm Hi HM B.
  - cbn [Nat.mul farN]. replace (i + 3 * Z.of_nat 0 - 1) with (i-1) by lia. apply Go_refl. split; lia.
  - replace (2 * S n)%nat with (2 + 2*n)%nat by lia. rewrite farN_add. cbn [farN].
    pose proof (far_ge m p q) as M1. pose proof (far_rd m p (iv C F1 (i-1)) q (iv C F3 i)) as R1. destruct (far m p q) as [m1 p1] eqn:F1'. cbn [fst] in M1.
    pose proof (far_ge m1 p1 q) as M2. pose proof (far_rd m1 p1 (iv C F3 i) q (iv C F1 (i+2))) as R2. destruct (far m1 p1 q) as [m2 p2] eqn:F2'. cbn [fst] in M2.
    cbn [iv snd] in *. assert (D * M <= D * m) by nia. assert (D * M <= D * m1) by nia.
    specialize (R1 ltac:(nia) ltac:(nia)). specialize (R2 ltac:(nia) ltac:(nia)).
    specialize (IH m2 p2 (i+3) ltac:(lia) ltac:(lia) ltac:(lia)). replace (i + 3 + 3 * Z.of_nat n) with (i + 3 * Z.of_nat (S n)) in IH by lia. specialize (IH B).
    destruct (farN (2*n) m2 p2 q) as [m' p']. change (S n) with (1+n)%nat at 1. eapply (Go_Cl C lo hi E); [|replace (i + 3 * Z.of_nat 1) with (i+3) by lia; exact IH].
    replace (i+3-1) with (i+2) by lia. eapply (pair_Go C lo hi H E e HE He G0 HG); [split; lia|lia|]. unfold rdPair, rdOne, iv. rewrite R1, R2. reflexivity.
Qed.
Lemma far_jump q m p g : farN 12 (m mod 3) p q = (m mod 3 + g, p) -> g mod 3 = 0 -> 0 <= g -> G0 <= m -> forall J i, 1 <= i -> (1 <= J)%nat ->
  snd (iv C F1 (i+18)) + e <= D * m -> snd (iv C F1 (i + 18 * Z.of_nat J)) + e <= D * (m + g * (Z.of_nat J - 1)) ->
  Go' (m,p,F1,i-1) (Cl' q i (6*J)) (m + g * Z.of_nat J, p, F1, i + 18 * Z.of_nat J - 1).
Proof.
  intros F G Hg Hm J i Hi HJ B1 BJ. pose proof D_pos. cbn [iv snd] in *.
  assert (P : forall j, farN 12 (m + g * j) p q = (m + g * (j+1), p)).
  { intro j. pose proof (Z.div_mod m 3 ltac:(lia)). pose proof (Z.div_mod g 3 ltac:(lia)). replace (m + g*j) with (m mod 3 + 3 * (m/3 + g/3*j)) by nia. rewrite farN_shift, F. cbn [fst snd]. f_equal. nia. }
  assert (K : forall j, (j <= J)%nat -> Go' (m,p,F1,i-1) (Cl' q i (6*j)) (m + g * Z.of_nat j, p, F1, i + 18 * Z.of_nat j - 1)); [|apply K; lia].
  induction j as [|j IH]; intro Hj.
  - replace (i + 18 * Z.of_nat 0 - 1) with (i-1) by lia. replace (m + g * Z.of_nat 0) with m by lia. apply Go_refl. split; lia.
  - specialize (IH ltac:(lia)). replace (6 * S j)%nat with (6*j+6)%nat by lia. eapply (Go_Cl C lo hi E); [exact IH|].
    replace (i + 3 * Z.of_nat (6*j)) with (i + 18 * Z.of_nat j) by lia.
    pose proof (far_pairs q (m + g * Z.of_nat j) 6 (m + g * Z.of_nat j) p (i + 18 * Z.of_nat j) ltac:(nia) ltac:(lia) ltac:(lia)) as X.
    change (2*6)%nat with 12%nat in X. rewrite P in X. replace (i + 18 * Z.of_nat (S j) - 1) with (i + 18 * Z.of_nat j + 3 * Z.of_nat 6 - 1) by lia.
    replace (m + g * Z.of_nat (S j)) with (m + g * (Z.of_nat j + 1)) by lia. apply X. cbn [iv snd].
    destruct (Z.eq_dec (Z.of_nat J) 1) as [E1|E1]; [replace (Z.of_nat j) with 0 by lia; lia|].
    set (y := Z.of_nat j) in *. set (n := Z.of_nat J) in *. assert (0 <= y <= n-1) by lia. set (T := t2 C) in *. set (b := b2 C) in *.
    assert (Q1 : (n-1) * (b + (i + 18*y + 3 * Z.of_nat 6) * T + e) <= (n-1) * (D * (m + g*y))); [|nia].
    assert (Q2 : (n-1-y) * (b + (i+18)*T + e) <= (n-1-y) * (D*m)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (Q3 : y * (b + (i+18*n)*T + e) <= y * (D * (m + g * (n-1)))) by (apply Z.mul_le_mono_nonneg_l; lia).
    replace (Z.of_nat 6) with 6 by reflexivity. nia.
Qed.
End Big.
