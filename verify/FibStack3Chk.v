From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd FibStack3Rf FibStack3Seg FibStack3Far BigUint FibBig FibStack3Tab FibStack3Big FibStack3Tie FibStack3Run FibStack3Pro FibStack3Log FibStack3Logb FibStack3Ex FibStack3Fast.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** The table, and good fractions near 3 log 2 *)
Definition spec := (Z*Z*Z*Z*bool)%type.
Section Conv.
Variables (C : Con) (sp : list spec).
Notation D := (cD C).
Definition cutv (x:spec) := let '(a,b,c,l,p) := x in (a * t1 C + b * h1 C + c * D, l, p).
Definition tab c0 := mkc (c0 + 6*D) (map cutv sp).
(* p, q, then q times 1, t1, h1, D, t2 *)
Definition vec := (Z*Z*Z*Z*Z*Z)%type.
Definition vadd (u v:vec) : vec := let '(a,b,c,d,e,f) := u in let '(a',b',c',d',e',f') := v in (a+a',b+b',c+c',d+d',e+e',f+f').
Definition VI (u:vec) := let '(p,q,x,y,z,w) := u in x = q * t1 C /\ y = q * h1 C /\ z = q * D /\ w = q * t2 C.
Definition emit (u:vec) : row := let '(p,q,x,y,z,w) := u in let pd := Z.shiftl p (cP C) in
  (q, Z.max (Z.abs (3*x - pd)) (Z.abs (3*w - pd)), fun _ => map (fun s:spec => let '(a,b,c,_,_) := s in a*x + b*y + c*z) sp).
Fixpoint conv n a b (u v:vec) : list row := match n with O => [] | S n =>
  if b <=? a then conv n (a-b) b u (vadd v u) else if 0 <? snd (fst (fst (fst (fst v)))) then emit v :: conv n b a v u else conv n b a v u end.
Lemma vadd_ok u v : VI u -> VI v -> VI (vadd u v).
Proof. destruct u as [ [ [ [ [a b] c] d] e] f], v as [ [ [ [ [a' b'] c'] d'] e'] f']. cbn. lia. Qed.
Lemma map_cl b l : map cl (mkc b l) = map (fun x => fst (fst x)) l.
Proof. induction l as [|[ [x l0] p] l IH]; [reflexivity|]. cbn [mkc map cl fst]. now rewrite IH. Qed.
Lemma emit_ok c0 u : 0 <= cP C -> D = 2^cP C -> VI u -> 0 < snd (fst (fst (fst (fst u)))) -> okrow C (tab c0) (emit u).
Proof.
  intros HP HD. destruct u as [ [ [ [ [p q] x] y] z] w]. cbn [fst snd VI]. intros (-> & -> & -> & ->) Q. unfold emit, okrow. exists p.
  rewrite Z.shiftl_mul_pow2, <-HD by exact HP. split; [f_equal; f_equal; ring|]. split; [|exact Q].
  rewrite <-(map_map cl (fun c => q * c)). unfold tab. rewrite map_cl, !map_map. apply map_ext. intros [ [ [ [a b] c] l] r]. cbn [cutv fst]. ring.
Qed.
Lemma conv_ok c0 : 0 <= cP C -> D = 2^cP C -> forall n a b u v, VI u -> VI v -> Forall (okrow C (tab c0)) (conv n a b u v).
Proof.
  intros HP HD. induction n as [|n IH]; intros a b u v U W; [constructor|]. cbn [conv]. destruct (b <=? a); [apply IH; [exact U|now apply vadd_ok]|].
  destruct (0 <? _) eqn:Q; [|now apply IH]. apply Z.ltb_lt in Q. constructor; [now apply emit_ok|now apply IH].
Qed.
End Conv.

Definition ofC C := {| w := Z.to_nat (cP C / 54); d2 := FibBig.ofz (2 * cD C); bt1 := FibBig.ofz (t1 C); bt2 := FibBig.ofz (t2 C); bh1 := FibBig.ofz (h1 C); bh2 := FibBig.ofz (h2 C); bs1 := FibBig.ofz (s1 C); bs2 := FibBig.ofz (s2 C); bb1 := FibBig.ofz (b1 C); bb2 := FibBig.ofz (b2 C) |}.
Lemma ofC_ok C : wz (w (ofC C)) = cP C -> cD C = 2^cP C -> cv (ofC C) = C /\ val (d2 (ofC C)) = 2 * 2^wz (w (ofC C)).
Proof. intros W D. unfold cv. rewrite W. unfold ofC. cbn [d2 bt1 bt2 bh1 bh2 bs1 bs2 bb1 bb2]. rewrite !ofz_ok, <-D. destruct C. split; reflexivity. Qed.
(* the good fractions on machine words *)
Definition vecB := (BZ*BZ*BZ*BZ*BZ*BZ)%type.
Definition vv (u:vecB) : vec := let '(a,b,c,d,e,f) := u in (val a,val b,val c,val d,val e,val f).
Definition vaddB (u v:vecB) : vecB := let '(a,b,c,d,e,f) := u in let '(a',b',c',d',e',f') := v in ((a+a')%B,(b+b')%B,(c+c')%B,(d+d')%B,(e+e')%B,(f+f')%B).
Definition babs x := if ($0 <=? x)%B then x else (-x)%B.
Definition bmax x y := if (x <=? y)%B then y else x.
Lemma babs_ok x : val (babs x) = Z.abs (val x).
Proof. unfold babs. rewrite bleb_ok, ofz_ok. destruct (Z.leb_spec 0 (val x)); rewrite ?bopp_ok; lia. Qed.
Lemma bmax_ok x y : val (bmax x y) = Z.max (val x) (val y).
Proof. unfold bmax. rewrite bleb_ok. destruct (Z.leb_spec (val x) (val y)); lia. Qed.
Section ConvB.
Variables (n0 : nat) (sp : list spec).
Definition emitB (u:vecB) : rowB := let '(p,q,x,y,z,w) := u in let pd := bshl n0 p in
  (q, bmax (babs ($3*x - pd)%B) (babs ($3*w - pd)%B), fun _ => map (fun s:spec => let '(a,b,c,_,_) := s in ($a*x + $b*y + $c*z)%B) sp).
Fixpoint convB n a b (u v:vecB) : list rowB := match n with O => [] | S n =>
  if (b <=? a)%B then convB n (a-b)%B b u (vaddB v u) else if ($0 <? snd (fst (fst (fst (fst v)))))%B then emitB v :: convB n b a v u else convB n b a v u end.
Lemma vaddB_ok u v : vv (vaddB u v) = vadd (vv u) (vv v).
Proof. destruct u as [ [ [ [ [a b] c] d] e] f], v as [ [ [ [ [a' b'] c'] d'] e'] f']. cbn. now rewrite !badd_ok. Qed.
Lemma emitB_ok C c0 u : cP C = wz n0 -> okrow C (tab C sp c0) (emit C sp (vv u)) -> okrow C (tab C sp c0) (vr (emitB u)).
Proof.
  intros W. destruct u as [ [ [ [ [p q] x] y] z] v]. cbn [vv emit emitB vr okrow]. intros (r & E1 & E2 & E3). exists r. rewrite bmax_ok, !babs_ok, !bmin_ok, !bmul_ok, bshl_ok, !ofz_ok.
  rewrite Z.shiftl_mul_pow2, W, (Z.mul_comm (val p)) in E1 by (rewrite W; unfold wz; lia). split; [exact E1|]. split; [|exact E3]. rewrite <-E2, map_map. apply map_ext. intros [ [ [ [a b] c] l] s]. now rewrite !badd_ok, !bmul_ok, !ofz_ok.
Qed.
Lemma convB_ok C c0 : cP C = wz n0 -> cD C = 2^cP C -> forall n a b u v, VI C (vv u) -> VI C (vv v) -> Forall (okrow C (tab C sp c0)) (map vr (convB n a b u v)).
Proof.
  intros W HD. induction n as [|n IH]; intros a b u v U V; [constructor|]. cbn [convB]. destruct (b <=? a)%B; [apply IH; [exact U|rewrite vaddB_ok; now apply vadd_ok]|].
  destruct (_ <? _)%B eqn:Q; [|now apply IH]. rewrite bltb_ok, ofz_ok in Q. apply Z.ltb_lt in Q. cbn [map]. constructor; [|now apply IH].
  apply emitB_ok; [exact W|]. apply emit_ok; [rewrite W; unfold wz; lia|exact HD|exact V|]. destruct v as [ [ [ [ [? ?] ?] ?] ?] ?]. exact Q.
Qed.
End ConvB.
(* the smaller of k / 6 and (A - g D) / (18 log 2 - g), from the leading parts and the numbers 2^(2P) / (18 log 2 - g) in l *)
Definition blen x := match x with Bp a => len a | Bn _ => O end.
Definition jfB (c:CB) (l:list (Z*BZ)) (A k _:BZ) (g:Z) : BZ := let k6 := bdiv6 k in let A := (A - bshl (w c) $g)%B in
  if (bmul $18 (bt2 c) <=? bshl (w c) $g)%B then k6 else match find (fun x => fst x =? g) l with None => ($0)%B | Some (_,r) =>
  if (A <=? $0)%B then ($0)%B else let n := S (blen A - w c) in
  let j := bshr (S n) (bshr (w c - 1) A * bshr (w c - n) r)%B in if (j <=? k6)%B then j else k6 end.

(** ** The whole computation *)
Record Par := { pP : Z; pn : nat; pE : Z; pE' : Z; pg : Z; px : nat; pp : nat; prx : nat; pcv : nat; pcl : nat }.
Definition cons_ok C e' cs g := (b1 C <=? b2 C) && (t1 C <=? t2 C) && (h1 C <=? h2 C) && (h2 C <=? 2 * t2 C) && (0 <? g) && (3 * t2 C <=? 6 * cD C) && match cs with [] => false | _ => true end && forallb (okcell C e' cs g) cs.
Definition cB (x:cell) : cellB := let '(a,b,l,p) := x in (FibBig.ofz a, FibBig.ofz b, FibBig.ofz l, p).
Lemma cB_ok cs : map vc (map cB cs) = cs.
Proof. induction cs as [|[ [ [a b] l] p] cs IH]; [reflexivity|]. cbn [map cB vc]. now rewrite !ofz_ok, IH. Qed.
Definition ivB c i := ((bb1 c + i * bt1 c)%B, (bb2 c + i * bt2 c)%B).
Lemma ivB_ok c i : vp (ivB c i) = iv (cv c) F1 (val i).
Proof. unfold vp, ivB, iv. cbn [fst snd]. now rewrite !badd_ok, !bmul_ok. Qed.
Definition finish (A:Par) (sp:list spec) C m1 x f i q gs := let P := pP A in let c := ofC C in
  let e := Z.shiftl 1 (P - pE A) in let e' := Z.shiftl 1 (P - pE' A) in let G0 := Z.max (2*pE A+40) (2*pE' A+40) in
  let y := ivB c i in let J := ad c f y in
  let c0 := cut0 0 (map (cutv C) sp) in let cs := tab C sp c0 in
  let rs := convB (w c) sp (pcv A) ($3 * bt1 c)%B (bshl (w c) $1)%B (($1)%B,($0)%B,($0)%B,($0)%B,($0)%B,($0)%B) (($0)%B,($1)%B,bt1 c,bh1 c,bshl (w c) ($1)%B,bt2 c) in
  let r := map (fun g => (g, FibBig.ofz (Z.shiftl 1 (2*P) / (18 * t2 C - g * cD C)))) [18;24] in
  (wz (w c) =? cP C) && (cP C =? P) && (0 <=? pE A) && (pE A <=? P) && (0 <=? pE' A) && (pE' A <=? P) && (G0 <=? m1) && ($0 <=? i)%B && cons_ok C e' cs (pg A) &&
  match zeros C e 3 m1 (bodd x) q (vp J) with Some (m2,p2) => run c (FibBig.ofz e) (map cB cs) (FibBig.ofz c0) (FibBig.ofz (pg A)) rs (jfB c r) (pcl A) ((FibBig.ofz m2,p2,f,i),J,(i + $1)%B,mv c y ($1)%B) gs | None => false end.
Definition check A sp (t:xstB) := match itn xstepB (px A) t with None => false | Some (m,v0,v1,j,r,s) => if ($0 <? s)%B then
  match itn pstepB (pp A) (m,v0,v1,j,r,($0)%B,s,s,bodd s,[]) with None => false | Some (m,v0,v1,j,L,e,lo,hi,_,g) =>
  match rxB (prx A) m v0 v1 j L with None => false | Some (m1,x) =>
  match rev g with OneB f i q::gs => match mkConB (pP A) (pn A) (val lo) (val hi) with None => false | Some C => finish A sp C m1 x f i q gs end | _ => false end end end else false end.
Lemma finish_ok A sp C lo hi m1 x f i q gs : Ok C lo hi -> 1 <= val x <= V m1 -> segs_ok (map vg gs) = true -> finish A sp C m1 x f i q gs = true ->
  forall l, Bs lo hi (map vg (OneB f i q::gs)) l -> RD m1 (val x) l.
Proof.
  intros H Hx Sg K l B. unfold finish in K. cbv zeta in K. set (c0 := cut0 0 (map (cutv C) sp)) in *. set (cs := tab C sp c0) in *. set (rs := convB _ _ _ _ _ _ _) in *. set (jf := jfB _ _) in *.
  apply andb_true_iff in K as [K R]. unfold cons_ok in K. rewrite !andb_true_iff, bleb_ok, ofz_ok, !Z.leb_le, !Z.eqb_eq, Z.ltb_lt in K.
  destruct K as [ [ [ [ [ [ [ [W EP] K1] K2] K3] K4] K5] K6] [ [ [ [ [ [ [B12 T12] H12] H22] Hg] T6] Ne] Tb] ].
  destruct (ofC_ok C W (oD _ _ _ H)) as [CV D2]. set (c := ofC C) in *. clearbody c.
  rewrite !Z.shiftl_mul_pow2, !Z.mul_1_l in * by lia. rewrite <-EP in *.
  assert (Ch : chain c0 cs (c0 + 6 * cD C)).
  { unfold cs, tab in *. pose proof (mkc_chain (c0 + 6*cD C) (map (cutv C) sp)) as X. destruct sp as [|s sp']; [discriminate|exact X]. }
  assert (CP : cD C = 2^wz (w c)) by (rewrite W; apply (oD _ _ _ H)).
  assert (Hrs : Forall (okrow C cs) (map vr rs)).
  { apply convB_ok; [now symmetry|apply (oD _ _ _ H)|..]; cbn [vv VI]; rewrite ?bshl_ok, ?ofz_ok; [lia|]. rewrite <-CP. change (val (bt1 c)) with (t1 (cv c)). change (val (bh1 c)) with (h1 (cv c)). change (val (bt2 c)) with (t2 (cv c)). rewrite CV. lia. }
  clearbody cs rs c0 jf. pose proof (ivB_ok c i) as Y. pose proof (ad_iv c (ivB c i) f (val i) Y) as YJ. rewrite CV in *. rewrite bodd_ok, YJ in R. destruct (zeros _ _ _ _ _ _ _) as [ [m2 p2]|] eqn:Z0; [|discriminate].
  set (e := 2^(cP C - pE A)) in *. set (e' := 2^(cP C - pE' A)) in *. set (G0 := Z.max (2*pE A+40) (2*pE' A+40)) in *.
  destruct B as (b & l' & -> & B1 & B2 & B). pose proof (iv_Sz C lo hi H f (val i) b ltac:(lia) B1) as Sb.
  assert (Hl : pz l') by (refine (Bs_pz c lo hi 0 0 e' (map cB cs) (FibBig.ofz (pg A)) jf _ _ (map vg gs) l' Sg B); rewrite ?CV, ?cB_ok, ?ofz_ok; assumption).
  destruct (zeros_sound C e (pE A) (conj K1 K2) eq_refl (oD _ _ _ H) (ot1 _ _ _ H) (oL1 _ _ _ H) _ b Sb 3 m1 _ q (val x) 0 m2 p2 ltac:(lia) Hx eq_refl ltac:(now rewrite Z.add_0_r) ltac:(lia) ltac:(lia) Z0) as (z & C1 & C2 & C3 & C4).
  specialize (C4 l' Hl). rewrite Z.add_0_r in C4. apply C4.
  assert (Fs : fine_st c G0 ((FibBig.ofz m2,p2,f,i),ad c f (ivB c i),(i + $1)%B,mv c (ivB c i) ($1)%B)).
  { unfold fine_st. cbn [vs fst snd]. rewrite CV, ofz_ok. split; [split; lia|]. split; [exact YJ|]. pose proof (mv_iv c (ivB c i) (val i) ($1)%B) as Y'. rewrite CV in Y'. specialize (Y' Y). rewrite badd_ok, ofz_ok in *. split; [lia|exact Y']. }
  pose proof (fun a1 a2 a3 a4 a5 => run_ok c lo hi (pE A) (FibBig.ofz e) (pE' A) e' G0 (map cB cs) (FibBig.ofz c0) (FibBig.ofz (pg A)) rs jf D2 a1 a2 a3 a4 a5) as X. rewrite CV, !cB_ok, !ofz_ok in X.
  specialize (X H (conj K1 K2) eq_refl ltac:(lia) (conj K3 K4) eq_refl ltac:(lia) B12 T12 H12 H22 Tb Ch Hg T6 Hrs (pcl A) gs _ Sg Fs R l' B).
  cbn [vs fst snd] in X. rewrite ofz_ok in X. apply (X b z); assumption.
Qed.
Theorem check_ok A sp t : XI (vx t) -> check A sp t = true -> XD (vx t).
Proof.
  intros I K. unfold check in K. destruct (itn xstepB _ t) as [ [ [ [ [ [m v0] v1] j] r] s]|] eqn:E1; [|discriminate].
  apply (itn_map vx _ _ xstepB_ok) in E1. apply xiter in E1 as [I1 G1]; [|exact I]. apply G1. clear I G1. destruct I1 as (E0 & E1 & Hm & Hj & Es & Hr). destruct (_ <? s)%B eqn:S0; [|discriminate]. rewrite bltb_ok, ofz_ok in S0. apply Z.ltb_lt in S0.
  destruct (itn pstepB _ _) as [ [ [ [ [ [ [ [ [ [m' v0'] v1'] j'] L] e] lo] hi] s'] g]|] eqn:E2; [|discriminate]. apply (itn_map vq _ _ pstepB_ok) in E2. cbn [vq map] in E2. rewrite bodd_ok, ofz_ok in E2.
  destruct (rxB _ _ _ _ _ _) as [ [m1 x]|] eqn:E3; [|discriminate]. pose proof (rxB_ok (prx A) m' v0' v1' j' L) as E3'. rewrite E3 in E3'. symmetry in E3'. cbn [omap fst snd] in E3'. clear E3. rename E3' into E3.
  destruct (rev g) as [|[f i q|] gs] eqn:Eg; try discriminate. destruct (mkConB _ _ _ _) as [C|] eqn:E4; [|discriminate].
  apply mkConB_ok in E4. unfold XD. assert (Eg' : rev (map vg g) = map vg (OneB f i q::gs)) by now rewrite <-map_rev, Eg.
  - refine (piter _ _ _ E2 _ (map val r) _ _).
    + intros r' (F0 & F1' & Fm & Fj & _ & _ & _ & _ & Fr & l & Er & B) J. subst r'. rewrite Eg' in *. rewrite F0, F1' in E3. apply Forall_app in Fr as [FL Fl].
      apply (rx_ok l Fl) in E3 as (X1 & X2 & X3); [|exact Fm|exact FL]. unfold PJ in J. rewrite Eg' in J. cbn [map vg segs_ok] in J. apply andb_true_iff in J as [_ J].
      specialize (X3 (finish_ok _ _ _ _ _ _ _ _ _ _ _ E4 X2 J K l B)). unfold DT. specialize (X3 [] (sm (map val L++l) + val j' - 1) ltac:(constructor)). rewrite app_nil_r in X3. apply X3.
      pose proof (sm_pz (map val L++l) ltac:(pzs)). lia.
    + pose proof (sm_pz (map val r) Hr). unfold PI. rewrite <-Es. change (2^0) with 1. do 5 (split; [assumption || lia|]). split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [exact Hr|]. exists []. split; [now rewrite app_nil_r|reflexivity].
    + reflexivity.
Qed.
