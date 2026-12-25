From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd FibStack3Rf.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Blocks f 2^i B, for the numbers B between lo and hi *)
Inductive fac := F1 | F3 | F7.
Definition fz f := match f with F1 => 1 | F3 => 3 | F7 => 7 end.
Definition iv C f i := match f with
  | F1 => (b1 C + i * t1 C, b2 C + i * t2 C)
  | F3 => (b1 C + i * t1 C + h1 C, b2 C + i * t2 C + h2 C)
  | F7 => (b1 C + i * t1 C + s1 C, b2 C + i * t2 C + s2 C) end.
Lemma nn_s5a z : 0 <= z -> nn (s5 * #z)%O.
Proof. intro H. apply nn_mul; [exists 3%nat; split; cbn; lia|apply nn_ofz, H]. Qed.
Section Log.
Variable P : Z.
Lemma Lw_mul A B r s : nn A -> nn B -> 0 <= r -> 0 <= s -> Lw P A r -> Lw P B s -> Lw P (A*B)%O (r+s).
Proof. unfold Lw. intros. rewrite Z2Nat.inj_add, pw_add, pw_dist by assumption. apply ole_mul; nn. Qed.
Lemma Uw_mul A B r s : nn A -> nn B -> 0 <= r -> 0 <= s -> Uw P A r -> Uw P B s -> Uw P (A*B)%O (r+s).
Proof. unfold Uw. intros. rewrite Z2Nat.inj_add, pw_add, pw_dist by assumption. apply ole_mul; nn. Qed.
Lemma Lw_pow r i : 0 <= r -> 0 <= i -> Lw P #2 r -> Lw P #(2^i) (i*r).
Proof.
  intros Hr Hi H. pattern i. apply natlike_ind; [| |exact Hi]; clear i Hi; [unfold Lw; change (2^0) with 1; rewrite pw_1; apply ole_refl|].
  intros i Hi IH. rewrite Z.pow_succ_r, ofz_mul by lia. replace (Z.succ i * r) with (r + i*r) by lia. apply Lw_mul; try nn; try assumption; lia.
Qed.
Lemma Uw_pow r i : 0 <= r -> 0 <= i -> Uw P #2 r -> Uw P #(2^i) (i*r).
Proof.
  intros Hr Hi H. pattern i. apply natlike_ind; [| |exact Hi]; clear i Hi; [unfold Uw; change (2^0) with 1; rewrite pw_1; apply ole_refl|].
  intros i Hi IH. rewrite Z.pow_succ_r, ofz_mul by lia. replace (Z.succ i * r) with (r + i*r) by lia. apply Uw_mul; try nn; try assumption; lia.
Qed.
Lemma Lw_mono A B r : nn A -> (A <= B)%O -> Lw P A r -> Lw P B r.
Proof. unfold Lw. intros N H G. eapply ole_trans; [exact G|]. now apply ole_pw. Qed.
Lemma Uw_mono A B r : nn A -> (A <= B)%O -> Uw P B r -> Uw P A r.
Proof. unfold Uw. intros N H G. eapply ole_trans; [|exact G]. now apply ole_pw. Qed.
End Log.
(* the constants are right for lo and hi *)
Record Ok C lo hi := {
  oP : 0 <= cP C; oD : cD C = 2^cP C; olo : 0 < lo; olh : lo <= hi;
  ot1 : 0 <= t1 C; oL1 : Lw (cP C) #2 (t1 C); ot2 : 0 <= t2 C; oL2 : Uw (cP C) #2 (t2 C);
  oh1 : 0 <= h1 C; oL3 : Lw (cP C) #3 (h1 C); oh2 : 0 <= h2 C; oL4 : Uw (cP C) #3 (h2 C);
  os1 : 0 <= s1 C; oL5 : Lw (cP C) #7 (s1 C); os2 : 0 <= s2 C; oL6 : Uw (cP C) #7 (s2 C);
  ob1 : 0 <= b1 C + 3 * cD C; oL7 : Lw (cP C) (s5 * #lo) (b1 C + 3 * cD C);
  ob2 : 0 <= b2 C + 3 * cD C; oL8 : Uw (cP C) (s5 * #hi) (b2 C + 3 * cD C) }.
Section Seg.
Variables (C : Con) (lo hi : Z).
Hypothesis (H : Ok C lo hi).
Definition Bl f i a := fz f * 2^i * lo <= a <= fz f * 2^i * hi.
Lemma iv_Sz f i a : 0 <= i -> Bl f i a -> Sz C (iv C f i) a.
Proof.
  intros Hi [A1 A2]. destruct H as [G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 G17 G18 G19 G20].
  pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) Hi) as P2.
  assert (Hf : 1 <= fz f) by (destruct f; cbn; lia).
  assert (Q : 0 < fz f * 2^i) by nia. assert (Q1 : 0 < fz f * 2^i * lo) by nia. assert (Q2 : 0 < fz f * 2^i * hi) by nia.
  set (L := fst (match f with F1 => (0,0) | F3 => (h1 C, h2 C) | F7 => (s1 C, s2 C) end)).
  set (U := snd (match f with F1 => (0,0) | F3 => (h1 C, h2 C) | F7 => (s1 C, s2 C) end)).
  assert (X : 0 <= L /\ 0 <= U /\ Lw (cP C) #(fz f) L /\ Uw (cP C) #(fz f) U).
  { unfold L, U. destruct f; cbn [fz fst snd]; auto. split; [lia|]. split; [lia|]. apply (L0 C). }
  destruct X as (X1 & X2 & X3 & X4). pose proof (Lw_pow _ _ i G5 Hi G6) as Y1. pose proof (Uw_pow _ _ i G7 Hi G8) as Y2.
  split; [lia|]. split.
  - replace (fst (iv C f i) + 3 * cD C) with (b1 C + 3 * cD C + i * t1 C + L) by (destruct f; cbn; lia).
    apply (Lw_mono _ (s5 * #lo * #(2^i) * #(fz f))%O).
    + repeat apply nn_mul; try (nn; fail). exists 3%nat; split; cbn; lia.
    + unfold ole. replace (s5 * #a - s5 * #lo * #(2 ^ i) * #(fz f))%O with (s5 * #(a - fz f * 2^i * lo))%O by (rewrite ofz_sub, !ofz_mul; ring). apply nn_s5a. lia.
    + apply Lw_mul; try assumption; try nia; [|nn|]; [|apply Lw_mul; try assumption; try nia; [apply nn_s5a; lia|nn] ]. apply nn_mul; [apply nn_s5a; lia|nn].
  - replace (snd (iv C f i) + 3 * cD C) with (b2 C + 3 * cD C + i * t2 C + U) by (destruct f; cbn; lia).
    apply (Uw_mono _ _ (s5 * #hi * #(2^i) * #(fz f))%O).
    + apply nn_s5a. lia.
    + unfold ole. replace (s5 * #hi * #(2 ^ i) * #(fz f) - s5 * #a)%O with (s5 * #(fz f * 2^i * hi - a))%O by (rewrite ofz_sub, !ofz_mul; ring). apply nn_s5a. lia.
    + apply Uw_mul; try assumption; try nia; [|nn|]; [|apply Uw_mul; try assumption; try nia; [apply nn_s5a; lia|nn] ]. apply nn_mul; [apply nn_s5a; lia|nn].
Qed.

(** ** Reading the queue: the state is level and parity of the counter, and the last block read *)
Variables (E e : Z).
Hypothesis (HE : 0 <= E <= cP C) (He : e = 2^(cP C - E)).
Variable (G0 : Z).
Hypothesis (HG : 2*E + 40 <= G0).
Definition RS := (Z * bool * fac * Z)%type.
Definition lev (s:RS) := fst (fst (fst s)).
Definition Rdy (s:RS) L := let '(m,p,f,i) := s in forall a c, 1 <= c <= 3 -> Z.odd (a+c) = p -> Bl f i a -> RD m (a+c) L.
Definition good (s:RS) := let '(m,p,f,i) := s in G0 <= m /\ 0 <= i.
(* from s the blocks with the property B lead to s' *)
Definition Go s (B:list Z -> Prop) s' := good s' /\ forall l L, B l -> pz L -> Rdy s' L -> pz l /\ Rdy s (l++L).
Lemma Go_trans s B s' B' s'' (B'':list Z -> Prop) : (forall l, B'' l -> exists l1 l2, l = l1 ++ l2 /\ B l1 /\ B' l2) -> Go s B s' -> Go s' B' s'' -> Go s B'' s''.
Proof.
  intros S [G1 G2] [K1 K2]. split; [exact K1|]. intros l L Hl HL R. destruct (S l Hl) as (l1 & l2 & -> & A1 & A2).
  destruct (K2 l2 L A2 HL R) as [Z2 R2]. destruct (G2 l1 (l2++L) A1 ltac:(pzs) R2) as [Z1 R1]. rewrite <-app_assoc. split; [pzs|exact R1].
Qed.
Definition rdOne (s:RS) f i q : option RS := let '(m,p,f0,i0) := s in
  match rd C e m p (iv C f0 i0) q (iv C f i) with Some (m',p') => Some (m',p',f,i) | None => None end.
Lemma ups_ge m p i l p' : ups C e m p i = Some (l,p') -> m <= l.
Proof. destruct i. unfold ups. intro G. cases G; try discriminate; injection G as <- <-; lia. Qed.
Lemma zeros_ge n : forall l p q i m' p', zeros C e n l p q i = Some (m',p') -> l < m'.
Proof. induction n; intros l p q i m' p' G; [discriminate|]. cbn [zeros] in G. cases G; [injection G as <- <-; lia| |discriminate]. apply IHn in G. lia. Qed.
Definition OneB f i q l := exists b, l = [b] /\ Bl f i b /\ Z.odd b = q.
Lemma one_Go s f i q s' : good s -> 0 <= i -> rdOne s f i q = Some s' -> Go s (OneB f i q) s' /\ lev s < lev s'.
Proof.
  destruct s as [ [ [m p] f0] i0]. intros [G1 G2] Hi R. unfold rdOne in R. destruct (rd _ _ _ _ _ _ _) as [ [m' p']|] eqn:Q; [|discriminate]. injection R as <-.
  assert (M : m < m'). { unfold rd in Q. destruct (ups C e m p (iv C f0 i0)) as [ [l p1]|] eqn:U; [|discriminate]. apply ups_ge in U. apply zeros_ge in Q. lia. }
  split; [|exact M]. split; [split; [lia|exact Hi]|]. intros l L (b & -> & Hb & Hq) HL R.
  assert (B0 : 0 < b) by (apply (iv_Sz f i b Hi Hb)). split; [pzs|]. intros a c Hc Hp Ha.
  destruct (rd_sound C e E HE He (oD _ _ _ H) (ot1 _ _ _ H) (ot2 _ _ _ H) (oL1 _ _ _ H) (oL2 _ _ _ H) m p (iv C f0 i0) q (iv C f i) a b c m' p'
    ltac:(apply iv_Sz; assumption) ltac:(apply iv_Sz; assumption) ltac:(lia) Hc Hp Hq Q) as (c' & C1 & C2 & C3 & C4).
  cbn [List.app]. apply C4; [exact HL|]. apply R; assumption.
Qed.
(* k pairs of blocks *)
Fixpoint Cl q i k l := match k with O => l = [] | S k => exists a b l', l = a::b::l' /\ Bl F3 i a /\ Bl F1 (i+2) b /\ Z.odd a = q /\ Z.odd b = q /\ Cl q (i+3) k l' end.
Lemma Cl_split q j : forall i k l, Cl q i (j+k) l -> exists l1 l2, l = l1 ++ l2 /\ Cl q i j l1 /\ Cl q (i + 3 * Z.of_nat j) k l2.
Proof.
  induction j as [|j IH]; intros i k l G; [exists [], l; rewrite Z.add_0_r; repeat split; exact G|].
  destruct G as (a & b & l' & -> & A1 & A2 & A3 & A4 & G). destruct (IH _ _ _ G) as (l1 & l2 & -> & B1 & B2).
  exists (a::b::l1), l2. split; [reflexivity|]. split; [exists a, b, l1; auto 10|]. replace (i + 3 * Z.of_nat (S j)) with (i + 3 + 3 * Z.of_nat j) by lia. exact B2.
Qed.
Definition rdPair s i q := match rdOne s F3 i q with Some s => rdOne s F1 (i+2) q | None => None end.
Lemma pair_Go s i q s' : good s -> 0 <= i -> rdPair s i q = Some s' -> Go s (Cl q i 1) s' /\ lev s < lev s'.
Proof.
  intros G Hi R. unfold rdPair in R. destruct (rdOne s F3 i q) as [s1|] eqn:Q; [|discriminate].
  apply one_Go in Q as [Q M]; [|exact G|exact Hi]. apply one_Go in R as [R M']; [|apply Q|lia]. split; [|lia].
  apply (Go_trans _ _ _ _ _ _) with (2:=Q) (3:=R). intros l (a & b & l' & -> & A1 & A2 & A3 & A4 & ->). exists [a], [b]. repeat split; [exists a|exists b]; auto.
Qed.
Lemma Go_refl s q i : good s -> Go s (Cl q i 0) s.
Proof. intro G. split; [exact G|]. intros l L -> HL R. split; [pzs|exact R]. Qed.
Lemma Go_Cl s q i j s' k s'' : Go s (Cl q i j) s' -> Go s' (Cl q (i + 3 * Z.of_nat j) k) s'' -> Go s (Cl q i (j+k)) s''.
Proof. intros A B. eapply Go_trans; [|exact A|exact B]. intros l Hl. now apply Cl_split. Qed.
End Seg.
