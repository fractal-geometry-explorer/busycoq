From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd FibStack3Rf FibStack3Seg FibStack3Run FibStack3Tie.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Many rounds, with the new blocks known only by approximate size *)
(* (m,V m,V (m+1),j), the old blocks, then e, lo, hi, parity: the sum is between 2^e lo and 2^e hi; the new blocks, last one first *)
Definition pst := (Z*Z*Z*Z*list Z*Z*Z*Z*bool*list seg)%type.
Definition PI (t:pst) r := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in
  v0 = V m /\ v1 = V (m+1) /\ 0 <= m /\ 1 <= j /\ 0 <= e /\ 0 < lo /\ 2^e * lo <= sm r <= 2^e * hi /\ Z.odd (sm r) = s /\ pz r /\
  exists l, r = L ++ l /\ Bs lo hi (rev g) l.
Definition nwt := (fac*Z*bool)%type.
Definition near S d (x:nwt) b := let '(f,i,q) := x in 0 <= i /\ fz f * 2^i * S - d <= b <= fz f * 2^i * S + d /\ Z.odd b = q /\ 0 <= b.
Definition width d e := if Z.log2 d <? e then 1 else Z.shiftr d e + 1.
Lemma width_ok d e : 0 < d -> 0 <= e -> d <= width d e * 2^e /\ 0 < width d e.
Proof.
  intros Hd He. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) He). unfold width. destruct (Z.log2 d <? e) eqn:Q; [apply Z.ltb_lt, Z.log2_lt_pow2 in Q; lia|].
  rewrite Z.shiftr_div_pow2 by exact He. pose proof (Z.div_mod d (2^e) ltac:(lia)). pose proof (Z.mod_pos_bound d (2^e) ltac:(lia)). pose proof (Z.div_pos d (2^e) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma Bl_mono lo hi lo' hi' f i a : 0 <= i -> lo' <= lo -> hi <= hi' -> Bl lo hi f i a -> Bl lo' hi' f i a.
Proof.
  unfold Bl. intros Hi A B [K1 K2]. pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) Hi). assert (0 < fz f * 2^i) by (destruct f; cbn [fz]; lia).
  pose proof (Z.mul_le_mono_pos_l lo' lo _ H0). pose proof (Z.mul_le_mono_pos_l hi hi' _ H0). lia.
Qed.
Lemma Cl_mono lo hi lo' hi' q : lo' <= lo -> hi <= hi' -> forall k i l, 0 <= i -> Cl lo hi q i k l -> Cl lo' hi' q i k l.
Proof.
  intros A B. induction k as [|k IH]; intros i l Hi K; [exact K|]. destruct K as (a & b & l' & E & K1 & K2 & K3 & K4 & K).
  exists a, b, l'. split; [exact E|]. split; [now apply (Bl_mono lo hi)|]. split; [apply (Bl_mono lo hi); try assumption; lia|]. split; [exact K3|]. split; [exact K4|]. apply IH; [lia|exact K].
Qed.
Lemma Bs_mono lo hi lo' hi' : lo' <= lo -> hi <= hi' -> forall g l, segs_ok g = true -> Bs lo hi g l -> Bs lo' hi' g l.
Proof.
  intros A B. induction g as [|[f i q|i k q] g IH]; intros l S K; cbn [Bs segs_ok] in *; [exact K|..]; apply andb_true_iff in S as [S1 S]; apply Z.leb_le in S1.
  - destruct K as (b & l' & E & K1 & K2 & K). exists b, l'. repeat (split; [try assumption; now apply (Bl_mono lo hi)|]). now apply IH.
  - destruct K as (l1 & l2 & E & K1 & K). exists l1, l2. split; [exact E|]. split; [now apply (Cl_mono lo hi)|]. now apply IH.
Qed.
Lemma Bs_app lo hi g' l' : forall g l, Bs lo hi g l -> Bs lo hi g' l' -> Bs lo hi (g++g') (l++l').
Proof.
  induction g as [|[f i q|i k q] g IH]; intros l K K'; cbn [Bs List.app] in *; [subst l; exact K'|..].
  - destruct K as (b & l1 & -> & K1 & K2 & K). exists b, (l1++l'). auto.
  - destruct K as (l1 & l2 & -> & K1 & K). exists l1, (l2++l'). rewrite app_assoc. auto.
Qed.
Lemma segs_app g' : forall g, segs_ok (g++g') = segs_ok g && segs_ok g'.
Proof. induction g as [|[f i q|i k q] g IH]; cbn [segs_ok List.app]; rewrite ?IH, ?andb_assoc; reflexivity. Qed.
Definition ones e (nw:list nwt) := map (fun x => let '(f,i,q) := x in One f (e+i) q) nw.
Definition push (t:pst) m v0 v1 j L nw de d s' : option pst := let '(_,_,_,_,_,e,lo,hi,_,g) := t in let w := width d e in
  if (0 <? lo - w) && (0 <? d) then Some (m,v0,v1,j,L,e+de,lo-w,hi+w,s',rev_append (ones e nw) g) else None.
Definition PJ (t:pst) := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in segs_ok (rev g) = true.
Lemma push_ok t r m v0 v1 j L nw de d s' t' L0 l nb : let '(_,_,_,_,L1,_,lo,hi,_,g) := t in L1 = L0 -> r = L0 ++ l -> Bs lo hi (rev g) l ->
  PI t r -> PJ t -> push t m v0 v1 j L nw de d s' = Some t' -> v0 = V m -> v1 = V (m+1) -> 0 <= m -> 1 <= j -> 0 <= de ->
  Forall2 (near (sm r) d) nw nb -> 2^de * sm r - d <= sm (L ++ l ++ nb) <= 2^de * sm r + d -> Z.odd (sm (L ++ l ++ nb)) = s' -> pz L -> PI t' (L ++ l ++ nb) /\ PJ t'.
Proof.
  destruct t as [ [ [ [ [ [ [ [ [m1 u0] u1] j1] L1] e] lo] hi] s1] g]. intros -> Er Hl (_ & _ & _ & _ & P1 & P2 & P3 & _ & P4 & _) J K V0' V1' Hm Hj Hde N Sm Hs HL.
  unfold push in K. destruct ((0 <? _) && (0 <? d)) eqn:Q; [|discriminate]. rewrite andb_true_iff, !Z.ltb_lt in Q. destruct Q as [Q1 Q2]. apply some_inj in K. subst t'.
  destruct (width_ok d e Q2 P1) as [W1 W0]. set (w := width d e) in *. clearbody w. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) P1) as E0. set (S := sm r) in *. unfold PJ in *. cbn [fst snd].
  rewrite rev_append_rev, rev_app_distr, rev_involutive.
  assert (F : forall x, 0 <= x -> 2^(e+x) = 2^e * 2^x) by (intros; apply Z.pow_add_r; lia).
  assert (G : forall x, 1 <= x -> x * (2^e * (lo-w)) <= x*S - d /\ x*S + d <= x * (2^e * (hi+w))).
  { intros x Hx. assert (x * (2^e*lo) <= x*S) by (apply Z.mul_le_mono_nonneg_l; lia). assert (x*S <= x * (2^e*hi)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (1 * (w*2^e) <= x * (w*2^e)) by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  assert (Zn : pz nb /\ Bs (lo-w) (hi+w) (ones e nw) nb /\ segs_ok (ones e nw) = true).
  { clear -N F G P1. induction N as [|[ [f i] q] b nw nb X _ IH]; [repeat split; constructor|]. destruct X as (X0 & X1 & X2 & X3). destruct IH as (I1 & I2 & I3).
    split; [now constructor|]. split; [|cbn [segs_ok ones map]; apply andb_true_iff; split; [apply Z.leb_le; lia|exact I3] ].
    exists b, nb. split; [reflexivity|]. split; [|split; [exact X2|exact I2] ]. unfold Bl. rewrite F by exact X0. pose proof (Z.pow_pos_nonneg 2 i ltac:(lia) X0).
    specialize (G (fz f * 2^i) ltac:(destruct f; cbn [fz]; lia)). lia. }
  destruct Zn as (Z1 & Z2 & Z3). rewrite Er in P4. apply Forall_app in P4 as [_ P4].
  split; [|rewrite segs_app, J, Z3; reflexivity]. unfold PI. do 4 (split; [assumption|]). split; [lia|]. split; [exact Q1|].
  split. { rewrite F by exact Hde. pose proof (Z.pow_pos_nonneg 2 de ltac:(lia) Hde). specialize (G (2^de) ltac:(lia)). lia. }
  split; [exact Hs|]. split; [pzs|]. exists (l++nb). split; [reflexivity|].
  rewrite rev_app_distr, rev_involutive. apply Bs_app; [|exact Z2]. apply (Bs_mono lo hi); try assumption; lia.
Qed.

Definition pstep (t:pst) : option pst := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in
  let o := Z.odd in let w1 := v0+v1+2 in let v3 := v1+w1+2 in
  if v0+2 <=? j then push t (m+1) v1 w1 (j-v0-1) L [(F1,0,xorb s (o j))] 1 j (o j) else
  if j <? v0 then let k := (v0+1-j)/2 in let q := negb (o v1) in let w := width v0 e in
    if (2 <=? m) && (1 <=? k) && eqb (xorb s (o (j+v0))) q then Some (m,v0,v1,j+2*k,L,e+3*k,lo,hi+w,s,Clm e k q::g) else None else
  match L with [] => None | a::L =>
  if j =? v0 then if (1 <=? m) && (0 <=? a) then push t (m+1) v1 w1 (a+1) L [(F1,0,xorb s (o (v0+v1))); (F1,1,o v1)] 2 (a+3*v0+2*v1+6) (o (a+v0)) else None else
  if (1 <=? m) && (0 <=? a) && (a+2 <=? v1) then push t (m+1) v1 w1 1 (a+1::L) [(F1,0,xorb s (o (v0+1))); (F3,1,o (v0+v1+1)); (F1,3,o (v0+v1+1))] 4 (4*a+9*v0+2*v1+8) (o v0) else
  if (v1+2 <=? a) && (a+3 <=? v3) then push t (m+1) v1 w1 1 (a+1::L) [(F1,0,xorb s (o (v0+1))); (F1,1,o (v0+1)); (F3,2,o (v0+1))] 4 (4*a+9*v0+2*v1+8) (o v0) else
  if (1 <=? m) && (v3+1 <=? a) && (a+2 <=? 2*v3) && (3 <=? v1) then
    push t (m+1) v1 w1 3 (a+1::L) [(F1,0,xorb s (o (v0+1))); (F1,1,o (v0+1)); (F1,2,o (v1+1)); (F7,3,true); (F1,6,o (v0+v1+1))] 7 (8*a+65*v0+14*v1+42) (o v0) else None end.
Definition PD (t:pst) := forall r, PI t r -> PJ t -> let '(m,_,_,j,_,_,_,_,_,_) := t in DT m j r.
(* k rounds of a climb *)
Lemma climb_n lo hi e q m : 2 <= m -> 0 <= e -> 0 < lo -> q = Z.odd (V (m+1) + 1) -> forall n i r j Y, 0 <= i -> 1 <= j -> j + 2 * Z.of_nat n <= V m + 1 -> pz r ->
  2^(e+i) * lo <= sm r -> sm r + V m <= Y -> Y <= 2^(e+i) * hi -> Z.odd (sm r + j + V m) = q ->
  exists l, Cl lo hi q (e+i) n l /\ pz l /\ 2^(e+i+3*Z.of_nat n) * lo <= sm (r++l) /\ sm (r++l) + V m <= 2^(e+i+3*Z.of_nat n) * hi /\ (n <> O -> Z.odd (sm (r++l) + j + V m) = q) /\
  (DT m (j + 2 * Z.of_nat n) (r++l) -> DT m j r).
Proof.
  intros Hm He Hlo Hq. induction n as [|n IH]; intros i r j Y Hi Hj Hn Hr A1 A2 A3 Hp.
  - exists []. rewrite app_nil_r. change (Z.of_nat 0) with 0. rewrite Z.mul_0_r, !Z.add_0_r. split; [reflexivity|]. split; [constructor|]. split; [exact A1|]. split; [lia|]. split; [congruence|auto].
  - pose proof (V_ge m). pose proof (V_ge (m-1)). pose proof (V_ge (m-2)). pose proof (V_rec (m-2) ltac:(lia)) as R1. pose proof (V_rec1 (m-2) ltac:(lia)) as R2.
    replace (m-2+2) with m in * by lia. replace (m-2+1) with (m-1) in * by lia. replace (m-2+3) with (m+1) in * by lia.
    pose proof (sm_pz r Hr) as Sr. pose proof (t_climb (m-2) r ltac:(lia) Hr j) as T. replace (m-2+2) with m in T by lia. replace (m-2+1) with (m-1) in T by lia. specialize (T ltac:(lia)). cbv zeta in T.
    set (b := 3 * sm r + j + V m - 2) in *. set (c := 4 * sm r + 2 * j + V m + V (m-1) + 1) in *.
    assert (Srb : sm (r ++ [b;c]) = 8 * sm r + 3 * j + 2 * V m + V (m-1) - 1) by (rewrite sm_app; cbn [fold_right]; unfold b, c; lia).
    assert (F : forall x, 0 <= x -> 2^(e+i+x) = 2^(e+i) * 2^x) by (intros; apply Z.pow_add_r; lia).
    assert (F3' : 2^(e+(i+3)) = 2^(e+i)*8) by (rewrite Z.add_assoc, F by lia; reflexivity). assert (F2' : 2^(e+i+2) = 2^(e+i)*4) by (rewrite F by lia; reflexivity).
    assert (Ob : Z.odd b = q) by (rewrite <-Hp; unfold b; rewrite !Z.odd_sub, !Z.odd_add, Z.odd_mul; destruct (Z.odd (sm r)), (Z.odd j), (Z.odd (V m)); reflexivity).
    assert (Oc : Z.odd c = q) by (rewrite Hq, R2; unfold c; rewrite !Z.odd_add, !Z.odd_mul; destruct (Z.odd (V (m-1))), (Z.odd (V m)); reflexivity).
    destruct (IH (i+3) (r++[b;c]) (j+2) (8*Y) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pzs; lia) ltac:(rewrite F3', Srb; lia) ltac:(rewrite Srb; lia) ltac:(rewrite F3'; lia)) as (l & L1 & L2 & L3 & L4 & L5 & L6).
    { rewrite Srb, Hq, R2. rewrite !Z.odd_add, ?Z.odd_sub, !Z.odd_add, !Z.odd_mul. destruct (Z.odd j), (Z.odd (V (m-1))), (Z.odd (V m)); reflexivity. }
    rewrite <-app_assoc in *. cbn [List.app] in *. exists (b::c::l). replace (e+i+3*Z.of_nat (S n)) with (e+(i+3)+3*Z.of_nat n) by lia.
    split. { exists b, c, l. split; [reflexivity|]. unfold Bl; cbn [fz]; rewrite F2'. split; [unfold b; lia|]. split; [unfold c; lia|]. split; [exact Ob|]. split; [exact Oc|]. replace (e+i+3) with (e+(i+3)) by lia. exact L1. }
    split; [pzs; lia|]. split; [exact L3|]. split; [exact L4|]. split.
    + intros _. destruct n as [|n]; [|specialize (L5 ltac:(discriminate)); replace (sm (r ++ b::c::l) + (j+2) + V m) with (sm (r ++ b::c::l) + j + V m + 2*1) in L5 by lia; rewrite Z.odd_add_mul_2 in L5; exact L5].
      cbn [Cl] in L1. subst l. rewrite Srb, Hq, R2. rewrite !Z.odd_add, ?Z.odd_sub, !Z.odd_add, !Z.odd_mul. destruct (Z.odd j), (Z.odd (V (m-1))), (Z.odd (V m)); reflexivity.
    + intro G. apply T. apply L6. now replace (j + 2 + 2 * Z.of_nat n) with (j + 2 * Z.of_nat (S n)) by lia.
Qed.
Ltac par := subst; cbn [fold_right List.app]; repeat progress rewrite ?Z.odd_sub, ?Z.odd_add, ?Z.odd_mul; repeat match goal with |- context[Z.odd ?x] => is_var x; destruct (Z.odd x) | |- context[Z.odd (sm ?x)] => destruct (Z.odd (sm x)) | |- context[Z.odd (V ?x)] => destruct (Z.odd (V x)) end; vm_compute; reflexivity.
Ltac nears := repeat (apply Forall2_cons || apply Forall2_nil); (split; [lia|split; [cbn [fz]; lia|split; [par|lia] ] ]).
Ltac sums := rewrite ?sm_app; cbn [fold_right List.app]; rewrite ?sm_app; cbn [fold_right].
Lemma pstep_ok t t' : pstep t = Some t' -> PD t' -> PD t.
Proof.
  destruct t as [ [ [ [ [ [ [ [ [m v0] v1] j] L] e] lo] hi] s] g]. intros K G r HP J. pose proof HP as (E0 & E1 & Hm & Hj & He & Hlo & Hs & Ps & Hr & l & Er & Hl).
  pose proof (V_ge m) as W0. pose proof (V_ge (m+1)) as W1. pose proof (V_rec m Hm) as W2. pose proof (V_rec1 m Hm) as W3. pose proof (V_S m Hm) as W4. rewrite <-E0, <-E1 in *.
  assert (W2' : v0 + v1 + 2 = V (m+1+1)) by (replace (m+1+1) with (m+2) by lia; lia).
  pose proof (push_ok (m,v0,v1,j,L,e,lo,hi,s,g) r) as PO. cbv beta iota in PO.
  unfold pstep in K. cbv zeta in K. destruct (v0+2 <=? j) eqn:Q1; [|destruct (j <? v0) eqn:Q2; [|destruct L as [|a L]; [discriminate|destruct (j =? v0) eqn:Q3] ] ].
  - apply Z.leb_le in Q1. edestruct PO as [P1 P2]; [reflexivity|exact Er|exact Hl|exact HP|exact J|exact K|assumption|assumption|lia|lia|lia| | | | |].
    { instantiate (1 := [sm r + j]). nears. }
    { rewrite app_assoc, <-Er. sums. lia. } { rewrite app_assoc, <-Er. sums. par. } { subst r. apply Forall_app in Hr. apply Hr. }
    apply (t_up m r Hm Hr j); [lia|]. rewrite app_assoc, <-Er in P1. rewrite <-E0.
    unfold push in K. match type of K with (if ?b then _ else _) = _ => destruct b; [|discriminate] end. apply some_inj in K. subst t'. exact (G _ P1 P2).
  - (* a climb *)
    apply Z.ltb_lt in Q2. destruct (_ && _ && _) eqn:Q; [|discriminate]. rewrite !andb_true_iff, !Z.leb_le in Q. destruct Q as [ [M2 K1] K2]. apply eqb_prop in K2.
    apply some_inj in K. subst t'. set (k := (v0+1-j)/2) in *. pose proof (Z.div_mod (v0+1-j) 2 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (v0+1-j) 2 ltac:(lia)) as D2. fold k in D1.
    destruct (width_ok v0 e ltac:(lia) He) as [X1 X2]. set (w := width v0 e) in *. clearbody w k. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) He) as X3.
    destruct (climb_n lo (hi+w) e (negb (Z.odd v1)) m M2 He Hlo ltac:(rewrite <-E1, Z.odd_add; destruct (Z.odd v1); reflexivity) (Z.to_nat k) 0 r j (2^e*(hi+w)) ltac:(lia) Hj ltac:(lia) Hr
      ltac:(rewrite Z.add_0_r; lia) ltac:(lia) ltac:(rewrite Z.add_0_r; lia)) as (l' & L1 & L2 & L3 & L4 & L5 & L6).
    { rewrite <-K2, <-E0, <-Ps, <-Z.add_assoc, (Z.odd_add (sm r)). reflexivity. }
    rewrite Z.add_0_r, Z2Nat.id in * by lia. specialize (L5 ltac:(lia)). apply L6. subst r. rewrite <-app_assoc in *. apply G.
    + unfold PI. do 4 (split; [try assumption; lia|]). split; [lia|]. split; [exact Hlo|]. split; [lia|]. split; [|split; [rewrite app_assoc; apply Forall_app; split; assumption|] ].
      { rewrite <-K2, <-E0 in L5. rewrite <-Z.add_assoc, Z.odd_add in L5. destruct (Z.odd (sm (L++l++l'))), s, (Z.odd (j+v0)); cbn in *; congruence. }
      exists (l++l'). split; [reflexivity|]. cbn [rev]. apply Bs_app; [apply (Bs_mono lo hi); try assumption; lia|]. exists l', []. rewrite app_nil_r. repeat split. exact L1.
    + unfold PJ. cbn [rev]. rewrite segs_app. apply andb_true_iff. split; [exact J|]. cbn. rewrite andb_true_r. now apply Z.leb_le.
  - (* a block is eaten *)
    apply Z.eqb_eq in Q3. destruct (_ && _) eqn:Q; [|discriminate]. rewrite andb_true_iff, !Z.leb_le in Q. destruct Q as [M1 Ha]. cbn [List.app] in Er. set (R := L++l) in *.
    assert (HR : pz R) by (rewrite Er in Hr; now inversion Hr). assert (SR : sm r = a + sm R) by (rewrite Er; reflexivity). pose proof (sm_pz R HR).
    pose proof (t_eat (m-1) R ltac:(lia) HR a Ha) as T. replace (m-1+1) with m in T by lia. replace (m-1+2) with (m+1) in T by lia. rewrite <-E0, <-E1 in T. cbv zeta in T.
    match type of T with DT _ _ (R ++ ?x) -> _ => assert (P0 : PI t' (L ++ l ++ x) /\ PJ t') end; [eapply PO; [reflexivity|..]; try exact K; try exact Er; try assumption; try reflexivity; try lia|].
    1: nears. 1: rewrite app_assoc; fold R; sums; lia. 1: rewrite app_assoc; fold R; sums; par. 1: subst R; now apply Forall_app in HR. destruct P0 as [P1 P2].
    rewrite Er, Q3. apply T. rewrite app_assoc in P1. fold R in P1.
    unfold push in K. match type of K with (if ?b then _ else _) = _ => destruct b; [|discriminate] end. apply some_inj in K. subst t'. exact (G _ P1 P2).
  - (* a block is reset *)
    apply Z.leb_gt in Q1. apply Z.ltb_ge in Q2. apply Z.eqb_neq in Q3. assert (Ej : j = v0+1) by lia. cbn [List.app] in Er. set (R := L++l) in *.
    assert (HR : pz R) by (rewrite Er in Hr; now inversion Hr). assert (SR : sm r = a + sm R) by (rewrite Er; reflexivity). pose proof (sm_pz R HR).
    assert (Ha : 0 <= a) by (rewrite Er in Hr; now inversion Hr).
    destruct ((1 <=? m) && (0 <=? a) && _) eqn:Q; [|destruct ((v1+2 <=? a) && _) eqn:Q'; [|destruct ((1 <=? m) && _ && _ && _) eqn:Q''; [|discriminate] ] ].
    + rewrite !andb_true_iff, !Z.leb_le in Q. 
      pose proof (t_bump (m-1) R ltac:(lia) HR a Ha) as T. replace (m-1+1) with m in T by lia. replace (m-1+2) with (m+1) in T by lia. rewrite <-E0, <-E1 in T. specialize (T ltac:(lia)). cbv zeta in T.
      match type of T with DT _ _ (_ :: R ++ ?x) -> _ => assert (P0 : PI t' ((a+1::L) ++ l ++ x) /\ PJ t') end; [eapply PO; [reflexivity|..]; try exact K; try exact Er; try assumption; try reflexivity; try lia|].
      1: nears. 1: cbn [List.app]; rewrite app_assoc; fold R; sums; lia. 1: cbn [List.app]; rewrite app_assoc; fold R; sums; par. 1: constructor; [lia|]; subst R; now apply Forall_app in HR. destruct P0 as [P1 P2].
      rewrite Er, Ej. apply T. cbn [List.app] in P1. rewrite app_assoc in P1. fold R in P1.
      unfold push in K. match type of K with (if ?b then _ else _) = _ => destruct b; [|discriminate] end. apply some_inj in K. subst t'. exact (G _ P1 P2).
    + rewrite !andb_true_iff, !Z.leb_le in Q'.
      pose proof (t_mid m R Hm HR a) as T. rewrite <-E0, <-E1 in T. specialize (T ltac:(lia) ltac:(lia)). cbv zeta in T.
      match type of T with DT _ _ (_ :: R ++ ?x) -> _ => assert (P0 : PI t' ((a+1::L) ++ l ++ x) /\ PJ t') end; [eapply PO; [reflexivity|..]; try exact K; try exact Er; try assumption; try reflexivity; try lia|].
      1: nears. 1: cbn [List.app]; rewrite app_assoc; fold R; sums; lia. 1: cbn [List.app]; rewrite app_assoc; fold R; sums; par. 1: constructor; [lia|]; subst R; now apply Forall_app in HR. destruct P0 as [P1 P2].
      rewrite Er, Ej. apply T. cbn [List.app] in P1. rewrite app_assoc in P1. fold R in P1.
      unfold push in K. match type of K with (if ?b then _ else _) = _ => destruct b; [|discriminate] end. apply some_inj in K. subst t'. exact (G _ P1 P2).
    + rewrite !andb_true_iff, !Z.leb_le in Q''.
      pose proof (t_upper (m-1) R a ltac:(lia) HR) as T. replace (m-1+1) with m in T by lia. replace (m-1+2) with (m+1) in T by lia. replace (m-1+4) with (m+3) in T by lia. rewrite <-E0, <-E1 in T.
      specialize (T ltac:(lia) ltac:(lia) ltac:(lia)). cbv zeta in T.
      match type of T with DT _ _ (_ :: R ++ ?x) -> _ => assert (P0 : PI t' ((a+1::L) ++ l ++ x) /\ PJ t') end; [eapply PO; [reflexivity|..]; try exact K; try exact Er; try assumption; try reflexivity; try lia|].
      1: nears. 1: cbn [List.app]; rewrite app_assoc; fold R; sums; lia. 1: cbn [List.app]; rewrite app_assoc; fold R; sums; par. 1: constructor; [lia|]; subst R; now apply Forall_app in HR. destruct P0 as [P1 P2].
      rewrite Er, Ej. apply T. cbn [List.app] in P1. rewrite app_assoc in P1. fold R in P1.
      unfold push in K. match type of K with (if ?b then _ else _) = _ => destruct b; [|discriminate] end. apply some_inj in K. subst t'. exact (G _ P1 P2).
Qed.
