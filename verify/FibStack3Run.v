From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd FibStack3Rf FibStack3Seg FibStack3Far FibBig FibStack3Tab FibStack3Big.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Reading the whole queue: single blocks, and climbs of k pairs *)
Inductive seg := One (f:fac) (i:Z) (q:bool) | Clm (i k:Z) (q:bool).
Fixpoint Bs lo hi (g:list seg) l := match g with [] => l = []
  | One f i q::g => exists b l', l = b::l' /\ Bl lo hi f i b /\ Z.odd b = q /\ Bs lo hi g l'
  | Clm i k q::g => exists l1 l2, l = l1++l2 /\ Cl lo hi q i (Z.to_nat k) l1 /\ Bs lo hi g l2 end.
Lemma some_inj {A} (a b:A) : Some a = Some b -> a = b. Proof. congruence. Qed.
Ltac inj2 H := apply some_inj in H; apply pair_equal_spec in H as [<- <-].
Section Run.
Variables (c : CB) (lo hi E : Z) (e : BZ) (E' e' G0 : Z) (cs : list cellB) (c0 g : BZ) (rs : list rowB) (jf : BZ -> BZ -> BZ -> Z -> BZ).
Notation C := (cv c).
Hypothesis (D2 : val (d2 c) = 2 * 2^wz (w c)).
Hypothesis (H : Ok C lo hi) (HE : 0 <= E <= cP C) (He : val e = 2^(cP C - E)) (HG : 2*E + 40 <= G0).
Hypothesis (HE' : 0 <= E' <= cP C) (He' : e' = 2^(cP C - E')) (HG' : 2*E' + 40 <= G0).
Hypothesis (B12 : b1 C <= b2 C) (T12 : t1 C <= t2 C) (H12 : h1 C <= h2 C) (H22 : h2 C <= 2 * t2 C).
Hypothesis (Tb : forallb (okcell C e' (map vc cs) (val g)) (map vc cs) = true) (Ch : chain (val c0) (map vc cs) (val c0+6*cD C)) (Hg : 0 < val g) (T6 : 3 * t2 C <= 6*cD C) (Hrs : Forall (okrow C (map vc cs)) (map vr rs)).
Notation D := (cD C).
Notation Go' := (Go lo hi G0).
Notation Cl' := (Cl lo hi).
Definition mv (y:BZ*BZ) d := let a := (d * bt1 c)%B in ((fst y + a)%B, (snd y + a + d * (bt2 c - bt1 c))%B).
Definition ad f (y:BZ*BZ) := match f with F1 => y | F3 => ((fst y + bh1 c)%B, (snd y + bh2 c)%B) | F7 => ((fst y + bs1 c)%B, (snd y + bs2 c)%B) end.
Lemma mv_iv y i d : vp y = iv C F1 i -> vp (mv y d) = iv C F1 (i + val d).
Proof. destruct y as [y1 y2]. unfold mv, iv, vp. cbn [fst snd]. intro K. apply pair_equal_spec in K as [K1 K2]. vals. rewrite K1, K2. f_equal; ring. Qed.
Lemma ad_iv y f i : vp y = iv C F1 i -> vp (ad f y) = iv C f i.
Proof. destruct y as [y1 y2]. intro K. destruct f; [exact K|..]; unfold ad, iv, vp in *; cbn [fst snd] in *; apply pair_equal_spec in K as [K1 K2]; vals; rewrite K1, K2; reflexivity. Qed.
(* state, size of the last block, next exponent and the size there *)
Definition rst := (RSB * (BZ*BZ) * BZ * (BZ*BZ))%type.
Definition fine_st (r:rst) := let '(s,U0,i,y) := r in good G0 (vs s) /\ vp U0 = iv C (snd (fst (vs s))) (snd (vs s)) /\ 1 <= val i /\ vp y = iv C F1 (val i).
(* J times six pairs far below the level; J comes from the function jf, which needs no proof *)
Definition farj (r:rst) k q : option (rst*BZ) := let '((m,p,f0,i0),U0,i,y) := r in let r0 := bmod3 m in
  let '(m1,p1) := farN 12 r0 p q in let g := m1 - r0 in
  if eqb p1 p && (g mod 3 =? 0) && facb f0 && (i0 =? i - (ofz 1))%B then
    let M := bshl (w c) m in let ye := (snd y + e)%B in let J := jf (M - ye)%B k m g in
    if ((ofz 1) <=? J)%B && (snd (mv y (ofz 18)) + e <=? M)%B && ((ofz 6)*J <=? k)%B then let y' := mv y ((ofz 18)*J)%B in
      if (snd y' + e <=? M + bshl (w c) ((ofz g) * (J - (ofz 1))))%B then Some (((m + (ofz g)*J)%B,p,F1,(i + (ofz 18)*J - (ofz 1))%B), mv y' (ofz (-1)), (i + (ofz 18)*J)%B, y', (k - (ofz 6)*J)%B) else None
    else None else None.
Definition pairj (r:rst) q : option rst := let '((m,p,_,_),U0,i,y) := r in let y3 := ad F3 y in
  match rdB c e m p U0 q y3 with None => None | Some (m,p) =>
  let y2 := mv y (ofz 2) in match rdB c e m p y3 q y2 with None => None | Some (m,p) => Some ((m,p,F1,(i + (ofz 2))%B),y2,(i + (ofz 3))%B,mv y (ofz 3)) end end.
Fixpoint climb n (r:rst) k q z : option rst := if (k =? (ofz 0))%B then Some r else match n with O => None | S n =>
  let '(s,U0,i,y) := r in let '(m,_,_,_) := s in
  match (if negb q then if ((ofz 100) <=? k)%B then if (bshl (w c) (m - (ofz 12)) <=? snd y)%B then
      match jumpB c g cs c0 0 rs s i k (fst y) (snd y) (fst z) (snd z) with Some s => Some s | None => jumpB c g cs c0 1 rs s i k (fst y) (snd y) (fst z) (snd z) end else None else None else None) with
  | Some s => Some (s, mv z (ofz (-1)), (i + (ofz 3)*k)%B, z)
  | None => match (if ((ofz 12) <=? k)%B then farj r k q else None) with
    | Some (r,k) => climb n r k q z
    | None => match pairj r q with Some r => climb n r (k - (ofz 1))%B q z | None => None end end end end.
Definition fatal m p U0 (J:BZ*BZ) := match upsB c e m p U0 with Some (l,p) => if eqb p (pvB l) then false else (bshl (w c) (l + (ofz 3)) + bt2 c + e <=? fst J)%B | None => false end.
(* the segments on machine words *)
Inductive segB := OneB (f:fac) (i:BZ) (q:bool) | ClmB (i k:BZ) (q:bool).
Definition vg (x:segB) := match x with OneB f i q => One f (val i) q | ClmB i k q => Clm (val i) (val k) q end.
Fixpoint run n (r:rst) (g:list segB) := let '(s,U0,i,y) := r in let '(m,p,_,_) := s in match g with [] => false
  | OneB f i1 q :: g => let y := mv y (i1 - i)%B in let J := ad f y in (ofz 1 <=? i1)%B && (fatal m p U0 J ||
      match rdB c e m p U0 q J with Some (m,p) => run n ((m,p,f,i1),J,i1,y) g | None => false end)
  | ClmB i1 k q :: g => let y := mv y (i1 - i)%B in (ofz 1 <=? i1)%B && (ofz 0 <=? k)%B && match climb n (s,U0,i1,y) k q (mv y (ofz 3*k)%B) with Some r => run n r g | None => false end end.

Lemma farj_ok r k q r' k' : fine_st r -> 0 <= val k -> farj r k q = Some (r',k') -> let '(s,_,i,_) := r in let '(s',_,i',_) := r' in
  fine_st r' /\ exists j, 0 <= j /\ val k = j + val k' /\ 0 <= val k' /\ val i' = val i + 3*j /\ Go' (vs s) (Cl' q (val i) (Z.to_nat j)) (vs s').
Proof.
  destruct r as [ [ [ [ [ [m p] f0] i0] U0] i] y]. intros (G & HI & Hi & Hy) Hk F. cbn [vs fst snd] in *. unfold farj in F. rewrite bmod3_ok in F. pose proof (farN_ge C E HE 12 q (val m mod 3) p) as M.
  destruct (farN 12 (val m mod 3) p q) as [m1 p1] eqn:N. cbn [fst] in M. set (g' := m1 - val m mod 3) in *.
  destruct (eqb p1 p && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [ [ [K1 K2] K3] K4]. apply eqb_prop in K1. subst p1. destruct f0; try discriminate. clear K3.
  vals. apply Z.eqb_eq in K2, K4. rewrite K4 in *.
  cbv zeta in F. set (J := jf _ _ _ _) in F. clearbody J. destruct (_ && _ && _) eqn:K; [|discriminate]. pose proof (mv_iv y (val i) (ofz 18) Hy) as Y18. pose proof (mv_iv y (val i) (ofz 18 * J)%B Hy) as YJ.
  rewrite !andb_true_iff in K. destruct K as [ [J1 K] J2]. set (y' := mv y (ofz 18 * J)%B) in *. set (y8 := mv y (ofz 18)) in *. clearbody y' y8. match type of F with (if ?b then _ else _) = _ => destruct b eqn:K'; [|discriminate] end. inj2 F.
  pose proof (mv_iv y' _ (ofz (-1)) YJ) as Y1. apply (f_equal snd) in Y18 as S18. apply (f_equal snd) in YJ as SJ. vals. rewrite !Z.leb_le in *. rewrite S18 in K. rewrite SJ in K'. clear S18 SJ Y18.
  assert (R : Go' (val m,p,F1,val i-1) (Cl' q (val i) (6*Z.to_nat (val J))) (val m + g' * Z.of_nat (Z.to_nat (val J)), p, F1, val i + 18 * Z.of_nat (Z.to_nat (val J)) - 1)).
  { apply (far_jump C lo hi E (val e) G0 H HE He HG H22) with (g:=g'); try assumption; try lia; [rewrite N; f_equal; lia|apply G|cbn [iv snd cv cD]; rewrite ?Z2Nat.id by lia; cbn [iv snd cv cD] in K'; lia]. }
  rewrite Z2Nat.id in R by lia. unfold fine_st. cbn [vs fst snd]. vals. split.
  - split; [apply R|]. split; [rewrite Y1; f_equal; lia|]. split; [lia|exact YJ].
  - exists (6*val J). do 4 (split; [lia|]). replace (Z.to_nat (6*val J)) with (6*Z.to_nat (val J))%nat by lia. exact R.
Qed.
Lemma rd_some e1 m p i q k m' p' : rdB c e1 m p i q k = Some (m',p') -> rd C (val e1) (val m) p (vp i) q (vp k) = Some (val m',p').
Proof. intro K. now rewrite <-(rdB_ok c D2), K. Qed.
Lemma pairj_ok r q r' : fine_st r -> pairj r q = Some r' -> let '(s,_,i,_) := r in let '(s',_,i',_) := r' in fine_st r' /\ val i' = val i + 3 /\ Go' (vs s) (Cl' q (val i) 1) (vs s').
Proof.
  destruct r as [ [ [ [ [ [m p] f0] i0] U0] i] y]. intros (G & HI & Hi & Hy) F. unfold pairj in F. cbn [vs fst snd] in *.
  destruct (rdB c e m p _ q _) as [ [m1 p1]|] eqn:R1; [|discriminate]. destruct (rdB c e m1 p1 _ q _) as [ [m2 p2]|] eqn:R2; [|discriminate]. apply some_inj in F. subst r'.
  apply rd_some in R1. apply rd_some in R2. pose proof (mv_iv y (val i) (ofz 2) Hy) as Y2. pose proof (mv_iv y (val i) (ofz 3) Hy) as Y3. rewrite HI, (ad_iv y F3 _ Hy) in R1. rewrite Y2, (ad_iv y F3 _ Hy) in R2. rewrite ofz_ok in *.
  assert (R : Go' (val m,p,f0,val i0) (Cl' q (val i) 1) (val m2,p2,F1,val i+2)).
  { eapply (pair_Go C lo hi H E (val e) HE He G0 HG); [exact G|lia|]. unfold rdPair, rdOne. now rewrite R1, R2. }
  unfold fine_st. cbn [vs fst snd]. rewrite !badd_ok, !ofz_ok. split; [|split; [reflexivity|exact R] ]. split; [apply R|]. split; [exact Y2|]. split; [lia|exact Y3].
Qed.
Lemma climb_ok q z : forall n r k r', fine_st r -> 0 <= val k -> vp z = iv C F1 (val (snd (fst r)) + 3*val k) -> climb n r k q z = Some r' ->
  let '(s,_,i,_) := r in let '(s',_,_,_) := r' in fine_st r' /\ Go' (vs s) (Cl' q (val i) (Z.to_nat (val k))) (vs s').
Proof.
  induction n as [|n IH]; intros r k r' F Hk Hz K; cbn [climb] in K; (destruct (k =? ofz 0)%B eqn:K0; rewrite beqb_ok, ofz_ok in K0; [apply some_inj in K; subst r'; apply Z.eqb_eq in K0; rewrite K0; destruct r as [ [ [s U0] i] y]; split; [exact F|apply Go_refl, F]|]); [discriminate|].
  destruct r as [ [ [ [ [ [m p] f0] i0] U0] i] y]. cbn [fst snd] in Hz.
  match type of K with match ?X with _ => _ end = _ => destruct X as [s'|] eqn:J end.
  - apply some_inj in K. subst r'. destruct q; [discriminate|]. cbn [negb] in J. do 2 match type of J with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    destruct F as (G & HI & Hi & Hy). set (s := (m,p,f0,i0)) in *.
    assert (R : Go' (vs s) (Cl' false (val i) (Z.to_nat (val k))) (vs s') /\ vs s' = (fst (fst (fst (vs s'))), snd (fst (fst (vs s'))), F1, val i+3*val k-1)).
    { assert (S : forall v, jumpB c g cs c0 v rs s i k (fst y) (snd y) (fst z) (snd z) = Some s' -> Go' (vs s) (Cl' false (val i) (Z.to_nat (val k))) (vs s') /\ vs s' = (fst (fst (fst (vs s'))), snd (fst (fst (vs s'))), F1, val i+3*val k-1)).
      { intros v X. pose proof (jumpB_ok c g cs c0 v rs s i k (fst y) (snd y) (fst z) (snd z)) as X'. rewrite X in X'. symmetry in X'.
        split; [eapply (jump_sound C lo hi E' e' G0) with (y:=vp y) (z:=vp z); eassumption|].
        clear -X'. unfold jump in X'. destruct (vs s) as [ [ [m1 p1] f1] i1].
        repeat match type of X' with match ?b with _ => _ end = _ => destruct b as [ [? ?]|]; [|discriminate] | (if ?b then _ else _) = _ => destruct b; [|discriminate] end. apply some_inj in X'. rewrite <-X'. reflexivity. }
      destruct (jumpB c g cs c0 0 rs _ _ _ _ _ _ _) as [s1|] eqn:J0; [apply some_inj in J; subst s1; now apply (S 0)|now apply (S 1)]. }
    destruct R as [R Es]. split; [|exact R]. split; [apply R|]. rewrite Es. cbn [fst snd]. rewrite (mv_iv z _ _ Hz). vals. split; [f_equal; lia|]. split; [lia|exact Hz].
  - clear J. destruct (if (ofz 12 <=? k)%B then farj _ k q else None) as [ [r1 k1]|] eqn:J.
    + destruct (ofz 12 <=? k)%B; [|discriminate]. apply farj_ok in J; [|exact F|exact Hk]. destruct r1 as [ [ [s1 I1] i1] y1]. destruct J as (F1' & j & J1 & J2 & J3 & J4 & J5).
      specialize (IH _ _ _ F1' J3 ltac:(cbn [fst snd]; rewrite Hz; f_equal; lia) K). cbn beta iota in IH. destruct r' as [ [ [s' U0'] i'] y']. destruct IH as [IH1 IH2]. split; [exact IH1|].
      replace (Z.to_nat (val k)) with (Z.to_nat j + Z.to_nat (val k1))%nat by lia. eapply (Go_Cl C lo hi E); [exact J5|]. rewrite Z2Nat.id by exact J1. rewrite <-J4. exact IH2.
    + clear J. destruct (pairj _ q) as [r1|] eqn:J; [|discriminate]. apply pairj_ok in J; [|exact F]. destruct r1 as [ [ [s1 I1] i1] y1]. destruct J as (F1' & J4 & J5). apply Z.eqb_neq in K0.
      specialize (IH _ (k-ofz 1)%B _ F1' ltac:(vals; lia) ltac:(cbn [fst snd]; vals; rewrite Hz; f_equal; lia) K). cbn beta iota in IH. destruct r' as [ [ [s' U0'] i'] y']. destruct IH as [IH1 IH2]. split; [exact IH1|].
      vals. replace (Z.to_nat (val k)) with (1 + Z.to_nat (val k-1))%nat by lia. eapply (Go_Cl C lo hi E); [exact J5|]. replace (val i + 3 * Z.of_nat 1) with (val i1) by lia. exact IH2.
Qed.
Lemma Cl_pz q : forall k i l, 0 <= i -> Cl' q i k l -> pz l.
Proof.
  induction k as [|k IH]; intros i l Hi K; [cbn in K; subst l; constructor|]. destruct K as (a & b & l' & -> & A & B & _ & _ & K).
  pose proof (proj1 (iv_Sz C lo hi H _ _ _ Hi A)). pose proof (proj1 (iv_Sz C lo hi H _ (i+2) _ ltac:(lia) B)). constructor; [lia|]. constructor; [lia|]. apply (IH (i+3)); [lia|exact K].
Qed.
Fixpoint segs_ok (g:list seg) := match g with [] => true | One _ i _::g => (0 <=? i) && segs_ok g | Clm i _ _::g => (0 <=? i) && segs_ok g end.
Lemma Bs_pz : forall gs l, segs_ok gs = true -> Bs lo hi gs l -> pz l.
Proof.
  induction gs as [|[f i q|i k q] t IH]; intros l S K; cbn [Bs segs_ok] in *; [subst l; constructor|..]; apply andb_true_iff in S as [S1 S]; apply Z.leb_le in S1.
  - destruct K as (b & l' & -> & B & _ & K). pose proof (proj1 (iv_Sz C lo hi H _ _ _ S1 B)). constructor; [lia|now apply IH].
  - destruct K as (l1 & l2 & -> & B & K). apply Forall_app. split; [now apply (Cl_pz q (Z.to_nat k) i)|now apply IH].
Qed.
Lemma fatal_ok m p f0 i0 f i l b U0 J : good G0 (val m,p,f0,i0) -> 0 <= i -> Bl lo hi f i b -> pz l -> vp U0 = iv C f0 i0 -> vp J = iv C f i -> fatal m p U0 J = true -> Rdy lo hi (val m,p,f0,i0) (b::l).
Proof.
  intros [G1 G2] Hi B Hl EU EJ F a x0 Hc Hp Ha. unfold fatal in F. pose proof (upsB_ok c D2 e m p U0) as U. destruct (upsB _ _ _ _ _) as [ [l1' p1]|]; [|discriminate]. cbn [mo] in U. rewrite EU in U. symmetry in U.
  rewrite pvB_ok in F. destruct (eqb p1 _) eqn:F1'; [discriminate|]. apply (f_equal fst) in EJ. vals. rewrite EJ in F. apply Z.leb_le in F. set (l1 := val l1') in *.
  pose proof (iv_Sz C lo hi H _ _ _ Hi B) as Sb. pose proof (iv_Sz C lo hi H _ _ _ G2 Ha) as Sa.
  assert (Hp' : pz (b::l)) by (pose proof (proj1 Sb); constructor; [lia|exact Hl]).
  destruct (ups_sound C (val e) E HE He (oD _ _ _ H) (ot1 _ _ _ H) (ot2 _ _ _ H) (oL1 _ _ _ H) (oL2 _ _ _ H) (val m) p _ a x0 l1 p1 Sa ltac:(lia) ltac:(lia) Hp U) as (x & X1 & X2 & X3 & X4).
  apply X4; [exact Hp'|]. apply (r_climb' C E HE); [lia|exact Hp'|exact X1|]. rewrite X2, F1'.
  pose proof (c_gt2 C (val e) E HE He (oD _ _ _ H) (ot2 _ _ _ H) (oL2 _ _ _ H) _ _ (l1+3) Sb ltac:(lia) F).
  pose proof (proj1 Sb). replace l1 with (l1-1+1) by lia. apply r_fatal; try assumption; try lia. replace (l1-1+4) with (l1+3) by lia. lia.
Qed.
Lemma run_ok n : forall gs r, segs_ok (map vg gs) = true -> fine_st r -> run n r gs = true -> forall l, Bs lo hi (map vg gs) l -> Rdy lo hi (vs (fst (fst (fst r)))) l.
Proof.
  induction gs as [|sg t IH]; intros r S F K l B; destruct r as [ [ [ [ [ [m p] f0] i0] U0] i] y]; [discriminate|]. cbn [run] in K. pose proof F as (G & HI & Hi & Hy). cbn [vs fst snd] in *.
  destruct sg as [f i' q|i' k q]; cbn [map vg Bs segs_ok] in *; apply andb_true_iff in S as [_ S]; pose proof (mv_iv y _ (i' - i)%B Hy) as Y; cbv zeta in K; set (y' := mv y (i' - i)%B) in *; clearbody y'; rewrite bmin_ok in Y; replace (val i + (val i' - val i)) with (val i') in Y by lia.
  - destruct B as (b & l' & -> & B1 & B2 & B). apply andb_true_iff in K as [Hi' K]. rewrite bleb_ok, ofz_ok in Hi'. apply Z.leb_le in Hi'. pose proof (ad_iv y' f _ Y) as YJ.
    pose proof (Bs_pz _ _ S B) as Hl. apply orb_true_iff in K as [K|K]; [apply (fatal_ok _ _ _ _ f (val i') _ _ U0 (ad f y')); try assumption; lia|].
    destruct (rdB _ _ _ _ _ _ _) as [ [m1 p1]|] eqn:R; [|discriminate]. apply rd_some in R. rewrite HI, YJ in R.
    destruct (one_Go C lo hi H E (val e) HE He G0 HG (val m,p,f0,val i0) f (val i') q (val m1,p1,f,val i') G ltac:(lia) ltac:(unfold rdOne; now rewrite R)) as [Q _].
    apply (proj2 Q [b] l'); [exists b; auto|exact Hl|]. assert (F' : fine_st ((m1,p1,f,i'),ad f y',i',y')).
    { unfold fine_st. cbn [vs fst snd]. split; [apply Q|]. split; [exact YJ|]. split; [lia|exact Y]. }
    exact (IH _ S F' K _ B).
  - destruct B as (l1 & l2 & -> & B1 & B). rewrite !andb_true_iff, !bleb_ok, !ofz_ok, !Z.leb_le in K. destruct K as [ [Hi' Hk] K].
    destruct (climb _ _ _ _ _) as [r'|] eqn:R; [|discriminate]. apply climb_ok in R; [|unfold fine_st; cbn [vs fst snd]; split; [exact G|]; split; [exact HI|]; split; [lia|exact Y]|exact Hk|cbn [fst snd]; rewrite (mv_iv y' _ _ Y); vals; f_equal; lia].
    destruct r' as [ [ [s' U0'] i1] y1']. destruct R as [F' Q]. apply (proj2 Q l1 l2 B1 (Bs_pz _ _ S B)). exact (IH _ S F' K _ B).
Qed.
End Run.
