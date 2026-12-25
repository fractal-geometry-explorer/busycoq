From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Reading one block, by intervals for its size *)
(* the precision 2^P, and bounds for the logarithms of 2, 3, 7 and of the common factor of the blocks *)
Record Con := { cP : Z; cD : Z; t1 : Z; t2 : Z; h1 : Z; h2 : Z; s1 : Z; s2 : Z; b1 : Z; b2 : Z }.
Definition pv m := negb (m mod 3 =? 0).
Ltac cases H := repeat match type of H with (if ?b then _ else _) = _ => let Q := fresh "Q" in destruct b eqn:Q; [|] end;
  rewrite ?andb_true_iff, ?orb_true_iff, ?Z.leb_le in *.
Section Read.
Variable (C : Con) (e : Z).
(* the counter x = a + c goes up until it fits its level: new level and parity; i is an interval for the size of a *)
Definition ups m p (i:Z*Z) : option (Z*bool) :=
  let (i1,i2) := i in let M := cD C * m in let M2 := M + 2 * cD C in
  if i2 + e <=? M then Some (m, p)
  else if (M + e <=? i1) && (i2 + e <=? M2) then Some (m+1, negb (xorb p (pv m)))
  else if (M2 + e <=? i1) && (i2 + e <=? M2 + t1 C) then Some (m+2, xorb p (pv (m+2)))
  else if (M2 + t2 C + e <=? i1) && (i2 + e <=? M2 + 2 * cD C) then Some (m+3, negb p)
  else None.
(* the size is away from the exact ones and below the fatal ones *)
Definition fine l (i:Z*Z) :=
  let (i1,i2) := i in let M := cD C * (l+1) in let M2 := M + 2 * cD C in
  (i2 + e <=? M) || ((M + e <=? i1) && (i2 + e <=? M2)) || ((M2 + e <=? i1) && (i2 + e <=? M2 + t1 C)).
(* the block of parity q is met at level l by a counter of parity p: level and parity after it *)
Fixpoint zeros n l p q i :=
  match n with O => None | S n =>
    if eqb p (pv l) then Some (l+1, negb q)
    else if fine l i then zeros n (l+1) true (negb q) i else None end.
Definition rd m p i q k := match ups m p i with Some (l,p) => zeros 3 l p q k | None => None end.

Variable (E : Z).
Hypothesis (HE : 0 <= E <= cP C) (He : e = 2^(cP C - E)) (HD : cD C = 2^cP C) (T1 : 0 <= t1 C) (T2 : 0 <= t2 C)
  (L1 : Lw (cP C) #2 (t1 C)) (L2 : Uw (cP C) #2 (t2 C)).
Definition Sz (i:Z*Z) a := 0 < a /\ Lw (cP C) (s5 * #a) (fst i + 3 * cD C) /\ Uw (cP C) (s5 * #a) (snd i + 3 * cD C).
Lemma L0 : Lw (cP C) #1 0 /\ Uw (cP C) #1 0.
Proof. unfold Lw, Uw. rewrite pw_1. split; apply ole_refl. Qed.
Section Cmp.
Variables (i : Z*Z) (a l : Z).
Hypothesis (Ia : Sz i a) (Hl : 2*E + 40 <= l).
Lemma c_lt : snd i + e <= cD C * l -> a + 10 <= V l.
Proof. intro H. pose proof (lt_lev (cP C) E HE 1 0 l a (snd i + 3 * cD C) ltac:(lia) ltac:(lia) Hl ltac:(apply Ia) ltac:(apply Ia)) as X. rewrite <-HD, <-He in X. specialize (X ltac:(lia) (proj1 L0)). lia. Qed.
Lemma c_gt : cD C * l + e <= fst i -> V l + 10 <= a.
Proof. intro H. pose proof (gt_lev (cP C) E HE 1 0 l a (fst i + 3 * cD C) ltac:(lia) ltac:(lia) Hl ltac:(apply Ia) ltac:(apply Ia)) as X. rewrite <-HD, <-He in X. specialize (X ltac:(lia) (proj2 L0)). lia. Qed.
Lemma c_lt2 : snd i + e <= cD C * l + t1 C -> a + 10 <= 2 * V l.
Proof. intro H. pose proof (lt_lev (cP C) E HE 2 (t1 C) l a (snd i + 3 * cD C) ltac:(lia) ltac:(lia) Hl ltac:(apply Ia) ltac:(apply Ia)) as X. rewrite <-HD, <-He in X. exact (X ltac:(lia) L1). Qed.
Lemma c_gt2 : cD C * l + t2 C + e <= fst i -> 2 * V l + 10 <= a.
Proof. intro H. pose proof (gt_lev (cP C) E HE 2 (t2 C) l a (fst i + 3 * cD C) ltac:(lia) ltac:(lia) Hl ltac:(apply Ia) ltac:(apply Ia)) as X. rewrite <-HD, <-He in X. exact (X ltac:(lia) L2). Qed.
End Cmp.
Lemma pv_V m : 0 <= m -> Z.odd (V m) = pv m.
Proof.
  intro H. unfold pv. enough (G : forall k, 0 <= k -> Z.odd (V (3*k)) = false /\ Z.odd (V (3*k+1)) = true).
  { rewrite (Z.div_mod m 3) at 1 by lia. pose proof (Z.mod_pos_bound m 3 ltac:(lia)). destruct (G (m/3) ltac:(apply Z.div_pos; lia)) as [G0 G1].
    pose proof (V_rec (3*(m/3)) ltac:(pose proof (Z.div_pos m 3 H); lia)) as R.
    assert (m mod 3 = 0 \/ m mod 3 = 1 \/ m mod 3 = 2) as O by lia. destruct O as [O|O]; [|destruct O as [O|O] ]; rewrite O.
    - now rewrite Z.add_0_r. - exact G1. - rewrite R, !Z.odd_add, G0, G1. reflexivity. }
  apply natlike_ind; [split; reflexivity|]. intros k Hk [G0 G1]. pose proof (V_rec (3*k) ltac:(lia)) as R.
  pose proof (V_rec1 (3*k) ltac:(lia)) as R1. pose proof (V_rec (3*k+2) ltac:(lia)) as R2.
  replace (3*k+2+2) with (3*Z.succ k+1) in R2 by lia. replace (3*k+2+1) with (3*k+3) in R2 by lia. replace (3 * Z.succ k) with (3*k+3) in * by lia.
  rewrite R2, R1, R, !Z.odd_add, G0, G1. split; reflexivity.
Qed.
Lemma r_climb' m x l : 2 <= m -> pz l -> 1 <= x <= V m -> RD m (if eqb (Z.odd x) (pv m) then V m else V m + 1) l -> RD m x l.
Proof. intros H Hl Hx G. rewrite <-pv_V in G by lia. replace m with (m-2+2) in * by lia. apply r_climb; try assumption; lia. Qed.
Lemma r_eats' m a l : 1 <= m -> 0 <= a -> pz l -> RD (m+1) (a+1) l -> RD m (V m) (a::l).
Proof. intros H Ha Hl G. replace m with (m-1+1) at 1 2 by lia. apply r_eats; try assumption; try lia. now replace (m-1+2) with (m+1) by lia. Qed.
Lemma r_zero' m a l : 1 <= m -> 0 <= a -> pz l -> ok_size m a -> RD (m+1) 1 (a+1::l) -> RD m (V m + 1) (a::l).
Proof.
  intros H Ha Hl O G. pose proof (r_zero (m-1) a l) as R. replace (m-1+1) with m in R by lia. replace (m-1+2) with (m+1) in R by lia.
  apply R; try assumption; lia.
Qed.
Ltac odds := rewrite ?Z.odd_add in *; repeat match goal with |- context[Z.odd ?x] => destruct (Z.odd x) | H : context[Z.odd ?x] |- _ => destruct (Z.odd x) end; cbn in *; congruence.

Lemma ups_sound m p i a c l p' : Sz i a -> 2*E + 40 <= m -> 1 <= c <= 6 -> Z.odd (a+c) = p -> ups m p i = Some (l,p') ->
  exists x, 1 <= x <= V l /\ Z.odd x = p' /\ m <= l /\ forall L, pz L -> RD l x L -> RD m (a+c) L.
Proof.
  intros I Hm Hc Hp H. destruct i as [i1 i2]. unfold ups in H. pose proof (proj1 I) as A.
  pose proof (V_rec m ltac:(lia)) as R0. pose proof (V_rec1 m ltac:(lia)) as R1. pose proof (V_rec (m+2) ltac:(lia)) as R2.
  replace (m+2+1) with (m+3) in R2 by lia. replace (m+2+2) with (m+4) in R2 by lia. pose proof (V_ge m). pose proof (V_ge (m+1)).
  pose proof (pv_V m ltac:(lia)) as P0. pose proof (pv_V (m+2) ltac:(lia)) as P2.
  cases H; try discriminate; injection H as <- <-.
  - pose proof (c_lt _ _ _ I Hm Q). exists (a+c). repeat split; try lia; auto.
  - pose proof (c_gt _ _ _ I Hm (proj1 Q0)). pose proof (c_lt _ _ (m+2) I ltac:(lia) ltac:(cbn; lia)).
    exists (a + c - V m - 1). repeat split; try lia; [rewrite <-P0, <-Hp; clear; rewrite !Z.odd_sub; destruct (Z.odd (a+c)), (Z.odd (V m)); reflexivity|].
    intros L HL G. apply r_up; try assumption; try lia.
  - pose proof (c_gt _ _ (m+2) I ltac:(lia) ltac:(cbn; lia)). pose proof (c_lt2 _ _ (m+2) I ltac:(lia) ltac:(cbn; lia)).
    exists (a + c - V m - 1 - V (m+1) - 1). repeat split; try lia.
    + replace (a + c - V m - 1 - V (m+1) - 1) with (a + c - V (m+2)) by lia. rewrite <-P2, <-Hp, Z.odd_sub. reflexivity.
    + intros L HL G. apply r_up; try assumption; try lia. apply r_up; try assumption; try lia. now replace (m+1+1) with (m+2) by lia.
  - pose proof (c_gt2 _ _ (m+2) I ltac:(lia) ltac:(cbn; lia)). pose proof (c_lt _ _ (m+4) I ltac:(lia) ltac:(cbn; lia)).
    exists (a + c - V m - 1 - V (m+1) - 1 - V (m+2) - 1). repeat split; try lia.
    + replace (a + c - V m - 1 - V (m+1) - 1 - V (m+2) - 1) with (a + c - 2 * V (m+2) - 1) by lia. rewrite <-Hp, !Z.odd_sub, Z.odd_mul. destruct (Z.odd (a+c)); reflexivity.
    + intros L HL G. apply r_up; try assumption; try lia. apply r_up; try assumption; try lia. replace (m+1+1) with (m+2) by lia.
      apply r_up; try assumption; try lia. now replace (m+2+1) with (m+3) by lia.
Qed.
Lemma fine_sound l i a c : Sz i a -> 2*E + 40 <= l -> 0 <= c <= 6 -> fine l i = true -> ok_size l (a+c).
Proof.
  intros I Hl Hc H. destruct i as [i1 i2]. unfold fine in H. unfold ok_size.
  rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le in H. destruct H as [H|H]; [destruct H as [H|H]|].
  - pose proof (c_lt _ _ (l+1) I ltac:(lia) H). lia.
  - pose proof (c_gt _ _ (l+1) I ltac:(lia) (proj1 H)). pose proof (c_lt _ _ (l+3) I ltac:(lia) ltac:(cbn; lia)). lia.
  - pose proof (c_gt _ _ (l+3) I ltac:(lia) ltac:(cbn; lia)). pose proof (c_lt2 _ _ (l+3) I ltac:(lia) ltac:(cbn; lia)). lia.
Qed.
Lemma zeros_sound k b : Sz k b -> forall n l p q x c m' p', 2*E + 40 <= l -> 1 <= x <= V l -> Z.odd x = p -> Z.odd (b+c) = q -> 0 <= c -> c + Z.of_nat n <= 6 ->
  zeros n l p q k = Some (m',p') -> exists c', 1 <= c' <= c + Z.of_nat n /\ Z.odd (b+c') = p' /\ l < m' /\
    forall L, pz L -> RD m' (b+c') L -> RD l x (b+c::L).
Proof.
  intros I. pose proof (proj1 I) as B. induction n as [|n IH]; intros l p q x c m' p' Hl Hx Hp Hq Hc Hn H; [discriminate|]. cbn [zeros] in H.
  assert (Q1 : Z.odd (b + (c+1)) = negb q) by (rewrite Z.add_assoc, Z.odd_add, Hq; apply xorb_true_r).
  destruct (eqb p (pv l)) eqn:Q.
  - injection H as <- <-. exists (c+1). repeat split; try lia; [exact Q1|]. intros L HL G. assert (pz (b+c::L)) by (constructor; [lia|exact HL]).
    apply r_climb'; try assumption; try lia. rewrite Hp, Q. apply r_eats'; try assumption; try lia. now replace (b+c+1) with (b+(c+1)) by lia.
  - destruct (fine l k) eqn:F; [|discriminate]. pose proof (V_pos l ltac:(lia)) as M.
    apply (IH _ _ _ 1 (c+1)) in H; try lia; try assumption; try reflexivity. destruct H as (c' & H1 & H2 & H3 & H4). exists c'. repeat split; try lia; [exact H2|].
    intros L HL G. assert (pz (b+c::L)) by (constructor; [lia|exact HL]). apply r_climb'; try assumption; try lia. rewrite Hp, Q.
    apply r_zero'; try assumption; try lia; [apply (fine_sound l k); try assumption; lia|]. specialize (H4 L HL G). now replace (b+c+1) with (b+(c+1)) by lia.
Qed.
(* one block *)
Lemma rd_sound m p i q k a b c m' p' : Sz i a -> Sz k b -> 2*E + 40 <= m -> 1 <= c <= 3 -> Z.odd (a+c) = p -> Z.odd b = q -> rd m p i q k = Some (m',p') ->
  exists c', 1 <= c' <= 3 /\ Z.odd (b+c') = p' /\ m < m' /\ forall L, pz L -> RD m' (b+c') L -> RD m (a+c) (b::L).
Proof.
  intros Ia Ib Hm Hc Hp Hq H. unfold rd in H. destruct (ups m p i) as [ [l p1]|] eqn:U; [|discriminate].
  apply (ups_sound _ _ _ a c) in U; try assumption; try lia. destruct U as (x & X1 & X2 & X3 & X4).
  apply (zeros_sound k b Ib 3 _ _ _ x 0) in H; try assumption; try lia; [|now rewrite Z.add_0_r].
  destruct H as (c' & H1 & H2 & H3 & H4). exists c'. repeat split; try lia; [exact H2|]. intros L HL G. pose proof (proj1 Ib). rewrite Z.add_0_r in H4.
  apply X4; [constructor; [lia|exact HL]|apply H4; assumption].
Qed.
End Read.
