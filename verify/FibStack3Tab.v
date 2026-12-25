From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd FibStack3Rf FibStack3Seg FibStack3Far.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** A table for the level and parity as a function of the size of the block *)
Definition cell := (Z*Z*Z*bool)%type.
Definition cl (c:cell) := let '(a,b,l,p) := c in a.
Definition ch (c:cell) := let '(a,b,l,p) := c in b.
Definition clv (c:cell) := let '(a,b,l,p) := c in l.
Definition cp (c:cell) := let '(a,b,l,p) := c in p.
Definition cut0 a (l:list (Z*Z*bool)) := match l with (x,_,_)::_ => x | [] => a end.
Fixpoint mkc b (l:list (Z*Z*bool)) : list cell := match l with [] => [] | (a,m,p)::l => (a,cut0 b l,m,p) :: mkc b l end.
Fixpoint chain a cs b := match cs with [] => a = b | c::cs => cl c = a /\ chain (ch c) cs b end.
Lemma mkc_chain b l : chain (cut0 b l) (mkc b l) b.
Proof. induction l as [|[ [a m] p] l IH]; [reflexivity|]. cbn. split; [reflexivity|exact IH]. Qed.
Lemma chain_hi b cs : forall a, chain a cs b -> forall c, In c cs -> ch c = b \/ exists c', In c' cs /\ cl c' = ch c.
Proof.
  induction cs as [|c0 cs IH]; intros a H c Hc; [destruct Hc|]. cbn [chain] in H. destruct H as [_ H]. destruct Hc as [->|Hc].
  - destruct cs as [|c1 cs]; [left; exact H|]. right. exists c1. split; [right; left; reflexivity|apply H].
  - destruct (IH _ H c Hc) as [K|(c' & K1 & K2)]; [now left|right; exists c'; split; [now right|exact K2] ].
Qed.
Lemma chain_bd b cs : forall a, chain a cs b -> (forall c, In c cs -> cl c <= ch c) -> a <= b /\ forall c, In c cs -> a <= cl c /\ ch c <= b.
Proof.
  induction cs as [|c0 cs IH]; intros a H M; [cbn in H; split; [lia|intros c [] ] |]. cbn [chain] in H. destruct H as [E H].
  destruct (IH _ H (fun c Hc => M c (or_intror Hc))) as [K1 K2]. pose proof (M c0 (or_introl eq_refl)). split; [lia|]. intros c [->|Hc]; [lia|]. specialize (K2 c Hc). lia.
Qed.
Lemma chain_cover b g y1 y2 : 0 < g -> y1 <= y2 -> y2 + g <= b -> forall cs a, chain a cs b -> a + g <= y1 -> (forall c, In c cs -> y2 + g <= ch c \/ ch c + g <= y1) ->
  exists c, In c cs /\ cl c + g <= y1 /\ y2 + g <= ch c.
Proof.
  intros Hg Hy Hb. induction cs as [|c cs IH]; intros a H A S; cbn [chain] in H; [lia|]. destruct H as [E H]. destruct (S c (or_introl eq_refl)) as [K|K].
  - exists c. repeat split; [now left|lia|exact K].
  - destruct (IH _ H K (fun c Hc => S c (or_intror Hc))) as (c' & X1 & X2). exists c'. split; [now right|exact X2].
Qed.

Lemma RS_eq (m m' i i':Z) (p:bool) (f:fac) : m = m' -> i = i' -> (m,p,f,i) = (m',p,f,i').
Proof. now intros -> ->. Qed.
Lemma all_good (Good:cell -> Prop) cs fl : Forall2 (fun c (b:bool) => b = true -> Good c) cs fl -> forallb (fun b => b) fl = true -> forall c, In c cs -> Good c.
Proof. induction 1 as [|c b l l' K _ IH]; [intros _ c []|]. cbn [forallb]. rewrite andb_true_iff. intros [K1 K2] c' [->|Hc]; [exact (K K1)|exact (IH K2 c' Hc)]. Qed.
Section Tab.
Variables (C : Con) (lo hi E e G0 : Z).
Hypothesis (H : Ok C lo hi) (HE : 0 <= E <= cP C) (He : e = 2^(cP C - E)) (HG : 2*E + 40 <= G0).
Hypothesis (B12 : b1 C <= b2 C) (T12 : t1 C <= t2 C) (H12 : h1 C <= h2 C) (H22 : h2 C <= 2 * t2 C).
Notation D := (cD C).
Notation Go' := (Go lo hi G0).
Notation Cl' := (Cl lo hi).
Definition sub (i j:Z*Z) := fst j <= fst i /\ fst i <= snd i /\ snd i <= snd j.
Definition sh u (i:Z*Z) := (fst i + 3*u*D, snd i + 3*u*D).
Let e0 : 0 < e := e_pos C E e HE He.
Let D0 : 0 < D. Proof. rewrite (oD _ _ _ H). apply Z.pow_pos_nonneg; [lia|apply (oP _ _ _ H)]. Qed.
Lemma ups_mono m p i j r : sub i j -> ups C e m p j = Some r -> ups C e m p i = Some r.
Proof.
  pose proof (ot1 _ _ _ H). destruct i as [i1 i2], j as [j1 j2]. unfold sub, ups. cbn [fst snd]. intros S K.
  repeat match type of K with (if ?b then _ else _) = _ => destruct b eqn:?; [|] end; try discriminate; rewrite <-K; clear K; bools;
  repeat match goal with |- (if ?b then _ else _) = _ => destruct b eqn:?; [|] end; bools; try reflexivity; exfalso; lia.
Qed.
Lemma fine_mono l i j : sub i j -> fine C e l j = true -> fine C e l i = true.
Proof. destruct i as [i1 i2], j as [j1 j2]. unfold sub, fine. cbn [fst snd]. intros S K. bools. lia. Qed.
Lemma zeros_mono i j : sub i j -> forall n l p q r, zeros C e n l p q j = Some r -> zeros C e n l p q i = Some r.
Proof.
  intros S. induction n as [|n IH]; intros l p q r K; [discriminate|]. cbn [zeros] in *. destruct (eqb p (pv l)); [exact K|].
  destruct (fine C e l j) eqn:F; [|discriminate]. rewrite (fine_mono _ _ _ S F). now apply IH.
Qed.
Lemma rd_mono m p i i' q j j' r : sub i i' -> sub j j' -> rd C e m p i' q j' = Some r -> rd C e m p i q j = Some r.
Proof.
  intros S1 S2 K. unfold rd in *. destruct (ups C e m p i') as [ [l p1]|] eqn:U; [|discriminate]. rewrite (ups_mono _ _ _ _ _ S1 U). now apply (zeros_mono _ _ S2).
Qed.
Definition shr u (r:option (Z*bool)) := match r with Some (m,p) => Some (m+3*u,p) | None => None end.
Lemma leb_eq a b c d : a - b = c - d -> (a <=? b) = (c <=? d).
Proof. intro K. apply eq_true_iff_eq. rewrite !Z.leb_le. lia. Qed.
Lemma ups_shift u m p i : ups C e (m+3*u) p (sh u i) = shr u (ups C e m p i).
Proof.
  destruct i as [i1 i2]. unfold ups, sh. cbn [fst snd]. replace (m+3*u+2) with (m+2+3*u) by lia. rewrite !pv_shift.
  rewrite (leb_eq (i2+3*u*D+e) (D*(m+3*u)) (i2+e) (D*m)) by ring.
  rewrite (leb_eq (D*(m+3*u)+e) (i1+3*u*D) (D*m+e) i1) by ring.
  rewrite (leb_eq (i2+3*u*D+e) (D*(m+3*u)+2*D) (i2+e) (D*m+2*D)) by ring.
  rewrite (leb_eq (D*(m+3*u)+2*D+e) (i1+3*u*D) (D*m+2*D+e) i1) by ring.
  rewrite (leb_eq (i2+3*u*D+e) (D*(m+3*u)+2*D+t1 C) (i2+e) (D*m+2*D+t1 C)) by ring.
  rewrite (leb_eq (D*(m+3*u)+2*D+t2 C+e) (i1+3*u*D) (D*m+2*D+t2 C+e) i1) by ring.
  rewrite (leb_eq (i2+3*u*D+e) (D*(m+3*u)+2*D+2*D) (i2+e) (D*m+2*D+2*D)) by ring.
  repeat match goal with |- context[if ?b then _ else _] => destruct b end; cbn [shr]; try reflexivity; do 2 f_equal; lia.
Qed.
Lemma fine_shift u m i : fine C e (m+3*u) (sh u i) = fine C e m i.
Proof.
  destruct i as [i1 i2]. unfold fine, sh. cbn [fst snd]. repeat first [apply leb_eq; ring | apply f_equal2].
Qed.
Lemma zeros_shift u i : forall n l p q, zeros C e n (l+3*u) p q (sh u i) = shr u (zeros C e n l p q i).
Proof.
  induction n as [|n IH]; intros l p q; [reflexivity|]. cbn [zeros]. rewrite pv_shift, fine_shift. destruct (eqb p (pv l)); [cbn; do 2 f_equal; lia|].
  destruct (fine C e l i); [|reflexivity]. replace (l+3*u+1) with (l+1+3*u) by lia. apply IH.
Qed.
Lemma rd_shift u m p i q j : rd C e (m+3*u) p (sh u i) q (sh u j) = shr u (rd C e m p i q j).
Proof. unfold rd. rewrite ups_shift. destruct (ups C e m p i) as [ [l p1]|]; [|reflexivity]. cbn [shr]. apply zeros_shift. Qed.

Variables (cs : list cell) (c0 g : Z).
Definition fit y1 y2 l p (c:cell) := (y2 <? cl c + g) || (ch c - g <? y1) || ((clv c =? l) && eqb (cp c) p).
Definition okat y1 y2 l p := forallb (fit y1 y2 l p) cs && forallb (fit (y1-6*D) (y2-6*D) (l-6) p) cs.
Definition okcell (c:cell) := let '(a,b,l,p) := c in let y1 := a+g in let y2 := b-g in (a <=? b) &&
  match rd C e l p (y1-t1 C, y2-t2 C) false (y1+h1 C, y2+h2 C) with None => false | Some (l,p) =>
  match rd C e l p (y1+h1 C, y2+h2 C) false (y1+2*t1 C, y2+2*t2 C) with None => false | Some (l,p) => okat (y1+3*t1 C) (y2+3*t2 C) l p end end.
Hypothesis (Tb : forallb okcell cs = true) (Ch : chain c0 cs (c0+6*D)) (Hg : 0 < g) (T6 : 3 * t2 C <= 6*D).
Definition NS y1 y2 x := forall j, y2 + g <= x + j*D \/ x + j*D + g <= y1.
Section Run.
Variables (i v : Z) (k : nat) (S0 : RS).
Hypothesis (Hi : 1 <= i) (HS : good G0 S0).
Let y n := iv C F1 (i + 3 * Z.of_nat n).
Hypothesis (N : forall n, (n <= k)%nat -> forall c, In c cs -> NS (fst (y n)) (snd (y n)) (cl c)).
Definition At n s := exists c z, In c cs /\ s = (clv c + 3*(2*z+v), cp c, F1, i + 3 * Z.of_nat n - 1) /\
  cl c + g + 3*(2*z+v)*D <= fst (y n) /\ snd (y n) + g <= ch c + 3*(2*z+v)*D.
Lemma y_ord n : fst (y n) <= snd (y n).
Proof. unfold y, iv. cbn [fst snd]. assert ((i + 3 * Z.of_nat n) * t1 C <= (i + 3 * Z.of_nat n) * t2 C) by (apply Z.mul_le_mono_nonneg_l; lia). lia. Qed.
Lemma tab_run n : (n <= k)%nat -> At 0 S0 -> exists s, At n s /\ Go' S0 (Cl' false i n) s.
Proof.
  intros Hn A0. pose proof (ot1 _ _ _ H) as T0. induction n as [|n IH].
  - exists S0. split; [exact A0|apply Go_refl; exact HS].
  - destruct (IH ltac:(lia)) as (s & (c & z & Hc & Es & A1 & A2) & G). clear IH. set (u := 2*z+v) in *.
    pose proof (proj1 (forallb_forall _ _) Tb) as Tc. pose proof (Tc c Hc) as K.
    assert (Mn : forall c, In c cs -> cl c <= ch c). { intros [ [ [a b] l] p] Hc'. specialize (Tc _ Hc'). unfold okcell in Tc. bools. apply Tc. }
    destruct (chain_bd _ _ _ Ch Mn) as [_ Bd]. pose proof (Bd c Hc) as Bc.
    pose proof (y_ord n) as O. pose proof (y_ord (S n)) as O'. pose proof (N (S n) Hn) as NN.
    assert (Y1 : fst (y (S n)) = fst (y n) + 3 * t1 C) by (unfold y, iv; cbn [fst snd]; lia).
    assert (Y2 : snd (y (S n)) = snd (y n) + 3 * t2 C) by (unfold y, iv; cbn [fst snd]; lia).
    destruct c as [ [ [a b] l] p]. cbn [cl ch clv cp] in *. unfold okcell in K. apply andb_true_iff in K as [_ K].
    destruct (rd C e l p _ false _) as [ [l1 p1]|] eqn:R1 in K; [|discriminate]. destruct (rd C e l1 p1 _ false _) as [ [l2 p2]|] eqn:R2 in K; [|discriminate].
    set (i' := i + 3 * Z.of_nat n) in *. assert (Hi' : 1 <= i') by lia.
    assert (V1 : iv C F1 (i'-1) = sh u (fst (y n) - 3*u*D - t1 C, snd (y n) - 3*u*D - t2 C)) by (unfold sh, y, iv; fold i'; cbn [fst snd]; f_equal; lia).
    assert (V2 : iv C F3 i' = sh u (fst (y n) - 3*u*D + h1 C, snd (y n) - 3*u*D + h2 C)) by (unfold sh, y, iv; fold i'; cbn [fst snd]; f_equal; lia).
    assert (V3 : iv C F1 (i'+2) = sh u (fst (y n) - 3*u*D + 2*t1 C, snd (y n) - 3*u*D + 2*t2 C)) by (unfold sh, y, iv; fold i'; cbn [fst snd]; f_equal; lia).
    assert (O1 : fst (y n) - t1 C <= snd (y n) - t2 C). { unfold y, iv; fold i'; cbn [fst snd]. assert ((i'-1) * t1 C <= (i'-1) * t2 C) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
    assert (Go' s (Cl' false i' 1) (l2+3*u,p2,F1,i'+2)) as G1.
    { eapply rd_mono in R1; [eapply rd_mono in R2|..]; [eapply (pair_Go C lo hi H E e HE He G0 HG); [apply G|lia|]|..].
      { subst s. unfold rdPair, rdOne. fold i'. rewrite V1, V2, rd_shift, R1. cbn [shr]. rewrite V2, V3, rd_shift, R2. reflexivity. }
      all: unfold sub; cbn [fst snd]; lia. }
    exists (l2+3*u,p2,F1,i'+2). split; [|replace (S n) with (n+1)%nat by lia; eapply (Go_Cl C lo hi E); [exact G|exact G1] ].
    (* the cell of the new size *)
    set (y1 := fst (y (S n))) in *. set (y2 := snd (y (S n))) in *.
    assert (NH : forall c, In c cs -> NS y1 y2 (ch c)).
    { intros c Hc'. destruct (chain_hi _ _ _ Ch c Hc') as [Eh|(c' & X1 & <-)]; [|now apply NN]. rewrite Eh. intro j.
      destruct cs as [|c1 cs']; [destruct Hc'|]. destruct Ch as [Ch1 _]. specialize (NN c1 (or_introl eq_refl) (6+j)). rewrite Ch1 in NN. lia. }
    unfold okat in K. apply andb_true_iff in K as [K0 K6]. rewrite forallb_forall in K0, K6.
    assert (exists d c', (d = 0 \/ d = 1) /\ In c' cs /\ cl c' + g <= y1 - 3*u*D - 6*d*D /\ y2 - 3*u*D - 6*d*D + g <= ch c') as (d & c' & Hd & Hc' & X1 & X2).
    { destruct cs as [|c1 cs'] eqn:Ecs; [destruct Hc|]. rewrite <-Ecs in *. pose proof Ch as Ch'. rewrite Ecs in Ch'. destruct Ch' as [Ch1 _].
      assert (Hc1 : In c1 cs) by (rewrite Ecs; now left). destruct (NN c1 Hc1 (3*u+6)) as [Q|Q]; rewrite Ch1 in Q.
      - destruct (chain_cover (c0+6*D) g (y1-3*u*D) (y2-3*u*D) Hg ltac:(lia) ltac:(lia) cs c0 Ch ltac:(lia)) as (c' & X1 & X2 & X3).
        { intros c' Hc'. destruct (NH c' Hc' (3*u)); lia. } exists 0, c'. repeat split; [now left|exact X1|lia|lia].
      - destruct (chain_cover (c0+6*D) g (y1-3*u*D-6*D) (y2-3*u*D-6*D) Hg ltac:(lia) ltac:(lia) cs c0 Ch ltac:(lia)) as (c' & X1 & X2 & X3).
        { intros c' Hc'. destruct (NH c' Hc' (3*u+6)); lia. } exists 1, c'. repeat split; [now right|exact X1|lia|lia]. }
    assert (Fit : clv c' = l2 - 6*d /\ cp c' = p2).
    { destruct Hd as [->| ->]; [specialize (K0 c' Hc'); rename K0 into K|specialize (K6 c' Hc'); rename K6 into K]; unfold fit in K; rewrite !orb_true_iff, andb_true_iff, !Z.ltb_lt, Z.eqb_eq in K;
      (destruct K as [ [K|K]|[K1 K2] ]; [lia|lia|]); apply eqb_prop in K2; (split; [lia|exact K2]). }
    destruct Fit as [F1' F2']. exists c', (z+d). split; [exact Hc'|]. split; [|fold y1 y2; unfold u in *; lia].
    rewrite F1', F2'. unfold u, i'. apply RS_eq; lia.
Qed.
End Run.

(** *** The jump, with a good fraction p/q near 3 log 2 to see that no size comes near the end of a cell *)
Notation P := (cP C).
(* q, how far q times 3 log 2 is from an integer, and the q-fold cell ends, computed when needed *)
Definition row := (Z*Z*(unit -> list Z))%type.
Definition okrow (r:row) := let '(q,d,qs) := r in exists p, d = Z.max (Z.abs (q*(3*t1 C) - p*D)) (Z.abs (q*(3*t2 C) - p*D)) /\ qs tt = map (fun c => q * cl c) cs /\ 0 < q.
Definition tst A B s x := let a := A - x in let f := Z.shiftl (Z.shiftr a P) P in (s <? a - f) && (s <? f + D - (B - x)).
Fixpoint upd A B s (fl:list bool) (qs:list Z) : list bool := match fl, qs with b::fl, x::qs => (if b then true else tst A B s x) :: upd A B s fl qs | _, _ => [] end.
Fixpoint covers n k y1 y2 (fl:list bool) (rs:list row) {struct rs} := if forallb (fun b => b) fl then true else match n, rs with
  | S n, (q,d,qs)::rs => if q <? k then covers (S n) k y1 y2 fl rs else covers n k y1 y2 (upd (q*y1) (q*y2) (q*g+k*d) fl (qs tt)) rs
  | _, _ => false end.
Lemma tst_NS i k x p q : 0 <= k -> 0 < q -> tst (q * fst (iv C F1 i)) (q * snd (iv C F1 i)) (q*g + k * Z.max (Z.abs (q*(3*t1 C) - p*D)) (Z.abs (q*(3*t2 C) - p*D))) (q*x) = true ->
  forall n, (n <= Z.to_nat k)%nat -> NS (fst (iv C F1 (i+3*Z.of_nat n))) (snd (iv C F1 (i+3*Z.of_nat n))) x.
Proof.
  intros Hk Q B n Hn j. unfold tst in B. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2, <-(oD _ _ _ H) in B by apply (oP _ _ _ H). rewrite !andb_true_iff, !Z.ltb_lt in B. destruct B as [B1 B2].
  replace (fst (iv C F1 (i+3*Z.of_nat n))) with (fst (iv C F1 i) + Z.of_nat n*(3*t1 C)) by (unfold iv; cbn [fst]; lia).
  replace (snd (iv C F1 (i+3*Z.of_nat n))) with (snd (iv C F1 i) + Z.of_nat n*(3*t2 C)) by (unfold iv; cbn [snd]; lia).
  set (y1 := fst (iv C F1 i)) in *. set (y2 := snd (iv C F1 i)) in *. set (z := Z.of_nat n) in *. assert (Hz : 0 <= z <= k) by lia.
  set (f := (q*y1 - q*x) / D) in *. set (d := Z.max _ _) in *. clearbody f y1 y2 z.
  assert (D1 : - d <= q*(3*t1 C) - p*D) by (unfold d; lia). assert (D2 : q*(3*t2 C) - p*D <= d) by (unfold d; lia). assert (D3 : 0 <= d) by (unfold d; lia). clearbody d.
  assert (Z1 : z * -d <= z * (q*(3*t1 C) - p*D)) by (apply Z.mul_le_mono_nonneg_l; lia). assert (Z2 : z * (q*(3*t2 C) - p*D) <= z*d) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Z3 : z*d <= k*d) by (apply Z.mul_le_mono_nonneg_r; lia).
  destruct (Z.le_gt_cases (j*q) (f + z*p)) as [L|L].
  - right. assert (L' : j*q*D <= (f+z*p)*D) by (apply Z.mul_le_mono_nonneg_r; lia). apply (Z.mul_le_mono_pos_l _ _ q Q). lia.
  - left. assert (L' : (f+z*p+1)*D <= j*q*D) by (apply Z.mul_le_mono_nonneg_r; lia). apply (Z.mul_le_mono_pos_l _ _ q Q). lia.
Qed.
Lemma covers_NS i k : 0 <= k -> forall rs, Forall okrow rs -> forall n fl,
  let Good c := forall n, (n <= Z.to_nat k)%nat -> NS (fst (iv C F1 (i+3*Z.of_nat n))) (snd (iv C F1 (i+3*Z.of_nat n))) (cl c) in
  Forall2 (fun c (b:bool) => b = true -> Good c) cs fl -> covers n k (fst (iv C F1 i)) (snd (iv C F1 i)) fl rs = true -> forall c, In c cs -> Good c.
Proof.
  intros Hk rs Hrs. induction Hrs as [|r rs Hr _ IH]; intros n fl Good F K.
  - destruct n; cbn [covers] in K; destruct (forallb _ fl) eqn:A; try discriminate; exact (all_good Good _ _ F A).
  - destruct r as [ [q d] qs]. destruct Hr as (p & -> & Eqs & Q). cbn [fst snd] in K. destruct n as [|n]; cbn [covers] in K; rewrite ?Eqs in K; (destruct (forallb _ fl) eqn:A; [exact (all_good Good _ _ F A)|]); [discriminate|].
    destruct (q <? k); (eapply IH; [|exact K]); [exact F|]. pose proof (fun x => tst_NS i k x p q Hk Q) as TT. clear -F TT. induction F as [|c b l l' K _ IH]; [constructor|]. cbn [map upd]. constructor; [|exact IH].
    destruct b; [exact K|]. intros T. exact (TT _ T).
Qed.
(* sizes y1..y2 are within the cell c *)
Definition fitc y1 y2 c := (cl c + g <=? y1) && (y2 + g <=? ch c).
(* the cell of the sizes y1..y2, with its number of turns *)
Definition find v y1 y2 := let z := Z.shiftr (y1 - c0 - 3*v*D) P / 6 in let s := 3*(2*z+v)*D in
  match List.find (fitc (y1-s) (y2-s)) cs with Some c => Some (z,c) | None => None end.
Definition only v y1 y2 z (c:cell) := let s := 3*(2*z+v)*D in forallb (fit (y1-s) (y2-s) (clv c) (cp c)) cs.
Lemma find_z v y1 : Z.shiftr (y1 - c0 - 3*v*D) P / 6 = (y1 - c0 - 3*v*D) / (6*D).
Proof. rewrite Z.shiftr_div_pow2, <-(oD _ _ _ H) by apply (oP _ _ _ H). rewrite Z.div_div by lia. f_equal. lia. Qed.
Lemma find_spec v y1 y2 z c : find v y1 y2 = Some (z,c) -> In c cs /\ cl c + g + 3*(2*z+v)*D <= y1 /\ y2 + g <= ch c + 3*(2*z+v)*D.
Proof.
  unfold find. cbv zeta. generalize (Z.shiftr (y1 - c0 - 3*v*D) P / 6). intro w. destruct (List.find _ cs) as [c'|] eqn:F; [|discriminate]. intro K. injection K as <- ->.
  apply find_some in F as [F1' F]. unfold fitc in F. rewrite andb_true_iff, !Z.leb_le in F. split; [exact F1'|]. lia.
Qed.
Lemma find_uniq v y1 y2 z c z' c' : y1 <= y2 -> find v y1 y2 = Some (z,c) -> only v y1 y2 z c = true -> In c' cs -> cl c' + g + 3*(2*z'+v)*D <= y1 -> y2 + g <= ch c' + 3*(2*z'+v)*D -> z' = z /\ clv c' = clv c /\ cp c' = cp c.
Proof.
  intros Hy F A Hc' X1 X2. unfold only in A. unfold find in F. cbv zeta in F. rewrite find_z in F. remember ((y1 - c0 - 3*v*D) / (6*D)) as w eqn:Ew. destruct (List.find _ cs) as [c1|]; [|discriminate]. injection F as -> ->. pose proof (eq_sym Ew) as Ez. clear Ew.
  assert (Mn : forall c, In c cs -> cl c <= ch c). { intros [ [ [a b] l] p] Hc. pose proof (proj1 (forallb_forall _ _) Tb _ Hc) as Tc. unfold okcell in Tc. bools. apply Tc. }
  destruct (chain_bd _ _ _ Ch Mn) as [_ Bd]. specialize (Bd c' Hc').
  assert (z' = z). { rewrite <-Ez. apply (Z.div_unique_pos _ _ _ (y1 - c0 - 3*v*D - 6*D*z')); lia. } subst z'. split; [reflexivity|].
  rewrite forallb_forall in A. specialize (A c' Hc'). unfold fit in A. rewrite !orb_true_iff, andb_true_iff, !Z.ltb_lt, Z.eqb_eq in A.
  destruct A as [ [A|A]|[A1 A2] ]; [lia|lia|]. apply eqb_prop in A2. now split.
Qed.
Definition facb f := match f with F1 => true | _ => false end.
Definition jump v (rs:list row) (s:RS) i k y1 y2 z1 z2 : option RS := let '(m,p,f,i0) := s in
  match find v y1 y2 with None => None | Some (z,c) =>
  if facb f && (i0 =? i-1) && (m =? clv c + 3*(2*z+v)) && eqb p (cp c) then
  match find v z1 z2 with None => None | Some (z',c') =>
  if only v z1 z2 z' c' && covers 6 k y1 y2 (map (fun _ => false) cs) rs then Some (clv c' + 3*(2*z'+v), cp c', F1, i + 3*k - 1) else None end else None end.
Lemma jump_sound v rs s i k y z s' : Forall okrow rs -> 1 <= i -> 0 <= k -> good G0 s -> y = iv C F1 i -> z = iv C F1 (i+3*k) ->
  jump v rs s i k (fst y) (snd y) (fst z) (snd z) = Some s' -> Go' s (Cl' false i (Z.to_nat k)) s'.
Proof.
  intros Hrs Hi Hk G -> -> J. destruct s as [ [ [m p] f] i0]. unfold jump in J. destruct (find v _ _) as [ [z c]|] eqn:F in J; [|discriminate].
  destruct (facb f && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff, !Z.eqb_eq in K. destruct K as [ [ [Kf ->] ->] Kp]. apply eqb_prop in Kp. subst p. destruct f; try discriminate. clear Kf.
  destruct (find v (fst (iv C F1 (i+3*k))) _) as [ [z' c']|] eqn:F' in J; [|discriminate]. destruct (only _ _ _ _ _ && covers _ _ _ _ _ _) eqn:B; [|discriminate]. apply andb_true_iff in B as [A B]. injection J as <-.
  assert (N : forall n, (n <= Z.to_nat k)%nat -> forall c, In c cs -> NS (fst (iv C F1 (i+3*Z.of_nat n))) (snd (iv C F1 (i+3*Z.of_nat n))) (cl c)).
  { intros n Hn c1 Hc1. refine (covers_NS i k Hk rs Hrs _ _ _ B c1 Hc1 n Hn). clear. induction cs; cbn; constructor; [discriminate|assumption]. }
  destruct (find_spec _ _ _ _ _ F) as (P1 & P2 & P3).
  destruct (tab_run i v (Z.to_nat k) _ Hi G N (Z.to_nat k) (le_n _)) as (s & (c1 & z1 & Q1 & Es & Q2 & Q3) & R).
  - exists c, z. split; [exact P1|]. change (Z.of_nat 0) with 0. rewrite Z.mul_0_r, Z.add_0_r. split; [reflexivity|]. split; assumption.
  - pose proof (y_ord i Hi (Z.to_nat k)) as O. cbv beta zeta in O, Q2, Q3. rewrite Z2Nat.id in O, Q2, Q3 by exact Hk.
    destruct (find_uniq _ _ _ _ _ _ _ O F' A Q1 Q2 Q3) as (-> & <- & <-). rewrite Es, Z2Nat.id in R by exact Hk. exact R.
Qed.
End Tab.
