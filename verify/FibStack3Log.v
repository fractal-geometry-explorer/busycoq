From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd FibStack3Rf FibStack3Seg.
From Coq Require Import ZArith Lia List Bool.
Open Scope Z_scope.

(** ** Computing the logarithms *)
Lemma nn_strict x y N : nn y -> (x * y)%O = #N -> 0 < N -> nn x.
Proof.
  intros Hy E HN. destruct (nn_total x) as [K|K]; [exact K|exfalso]. pose proof (nn_mul _ _ K Hy) as X.
  replace (-x*y)%O with (#(-N)) in X by (rewrite ofz_opp, <-E; ring). apply nn_ofz in X. lia.
Qed.
(* a bound for 2^Q / φ *)
Definition inv Q := (Z.sqrt (Z.shiftl 5 (2*Q)) - Z.shiftl 1 Q) / 2.
Definition inv_ok Q i := let a := Z.shiftl 1 Q in let b := i + 1 in (0 <=? i) && (i <=? a) && (b <=? a) && (0 <? a*a - a*i - i*i) && (0 <? b*b + a*b - a*a).
Lemma inv_1 a i : 0 <= i <= a -> 0 < a*a - a*i - i*i -> (#i * φ <= #a)%O.
Proof. intros H N. apply (nn_strict _ (a-i,i) _ ltac:(apply co_nn; split; cbn; lia)) with (2:=N). unfold ofz, omul, osub, oadd, oopp. cbn [fst snd]. f_equal; ring. Qed.
Lemma inv_2 a b : 0 <= b <= a -> 0 < b*b + a*b - a*a -> (#a <= #b * φ)%O.
Proof. intros H N. apply (nn_strict _ (a-b,b) _ ltac:(apply co_nn; split; cbn; lia)) with (2:=N). unfold ofz, omul, osub, oadd, oopp. cbn [fst snd]. f_equal; ring. Qed.
Lemma s5_ge u t : 0 <= u -> 0 <= t -> 0 < 5*(u*u) - t*t -> (#t <= s5 * #u)%O.
Proof.
  intros Hu Ht N. apply (nn_strict _ (s5 * #u + #t)%O _ ltac:(apply nn_add; [apply nn_s5a, Hu|apply nn_ofz, Ht])) with (2:=N).
  unfold ofz, omul, osub, oadd, oopp, s5. cbn [fst snd]. f_equal; ring.
Qed.
Lemma s5_le u t : 0 <= u -> 0 <= t -> 0 < t*t - 5*(u*u) -> (s5 * #u <= #t)%O.
Proof.
  intros Hu Ht N. apply (nn_strict _ (s5 * #u + #t)%O _ ltac:(apply nn_add; [apply nn_s5a, Hu|apply nn_ofz, Ht])) with (2:=N).
  unfold ofz, omul, osub, oadd, oopp, s5. cbn [fst snd]. f_equal; ring.
Qed.
Definition isq (r:bool) := if r then s5 else #1.
Lemma nn_isq r u : 0 <= u -> nn (isq r * #u)%O.
Proof. intro H. destruct r; [now apply nn_s5a|]. replace (isq false * #u)%O with (#u) by (cbn [isq]; ring). now apply nn_ofz. Qed.
(* (√5) a / 2^s: approximations with Q bits *)
Definition start (r:bool) Q a s := Z.shiftr (if r then Z.sqrt (Z.shiftl (5*(a*a)) (2*Q)) else Z.shiftl a Q) s.
Definition st_ok (r:bool) Q a s l := let u := Z.shiftl a Q in let t := Z.shiftl l s in let t' := Z.shiftl (l+1) s in (0 <=? l) && (0 <=? a) &&
  (if r then (0 <? 5*(u*u) - t*t) && (0 <? t'*t' - 5*(u*u)) else (t <=? u) && (u <=? t')).
Lemma st_1 r Q a s l : 0 <= Q -> 0 <= s -> st_ok r Q a s l = true -> 0 <= l /\ 0 <= a /\ (#l * #(2^s) <= isq r * #a * #(2^Q))%O /\ (isq r * #a * #(2^Q) <= #(l+1) * #(2^s))%O.
Proof.
  intros HQ Hs K. unfold st_ok in K. rewrite !Z.shiftl_mul_pow2 in K by assumption. rewrite !andb_true_iff, !Z.leb_le in K. destruct K as [ [K1 K2] K]. split; [exact K1|]. split; [exact K2|].
  pose proof (Z.pow_pos_nonneg 2 Q ltac:(lia) HQ). pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) Hs).
  replace (isq r * #a * #(2^Q))%O with (isq r * #(a*2^Q))%O by (rewrite ofz_mul; ring). rewrite <-!ofz_mul. destruct r; cbn [isq].
  - rewrite andb_true_iff, !Z.ltb_lt in K. split; [apply s5_ge|apply s5_le]; try nia; apply K.
  - rewrite andb_true_iff, !Z.leb_le in K. replace (#1 * #(a*2^Q))%O with (#(a*2^Q)) by ring. rewrite !ole_ofz. exact K.
Qed.
(* 2^P times the logarithm of (√5) a, with n squarings; t bounds that of 2 *)
Definition lga P n (r:bool) a s (t:Z*Z) : option (Z*Z) := let Q := Z.of_nat n + 40 in let i := inv Q in let l := start r Q a s in
  if (Z.of_nat n <=? P) && (0 <=? s) && inv_ok Q i && st_ok r Q a s l then
  match lg n Q i (i+1) l (l+1) with Some (r1,r2) => Some (Z.shiftl r1 (P - Z.of_nat n) + s * fst t, Z.shiftl r2 (P - Z.of_nat n) + s * snd t) | None => None end else None.
Lemma lga_ok P n r a s t r1 r2 : s = 0 \/ (0 <= fst t /\ 0 <= snd t /\ Lw P #2 (fst t) /\ Uw P #2 (snd t)) -> lga P n r a s t = Some (r1,r2) ->
  0 <= r1 /\ 0 <= r2 /\ Lw P (isq r * #a)%O r1 /\ Uw P (isq r * #a)%O r2.
Proof.
  intros T K. unfold lga in K. destruct (_ && inv_ok _ _ && _) eqn:C; [|discriminate]. rewrite !andb_true_iff, !Z.leb_le in C. destruct C as [ [ [C1 C2] C3] C4].
  set (Q := Z.of_nat n + 40) in *. set (i := inv Q) in *. set (l := start r Q a s) in *. clearbody i l. apply st_1 in C4 as (S1 & S2 & S3 & S4); [|lia|exact C2].
  unfold inv_ok in C3. rewrite Z.shiftl_mul_pow2, Z.mul_1_l, !andb_true_iff, !Z.leb_le, !Z.ltb_lt in C3 by lia. destruct C3 as [ [ [ [I1 I2] I3] I4] I5].
  destruct (lg _ _ _ _ _ _) as [ [q1 q2]|] eqn:L; [|discriminate]. assert (K' := f_equal (fun o => match o with Some x => x | None => (0,0) end) K). cbn beta iota in K'. apply pair_equal_spec in K' as [<- <-]. clear K.
  apply lg_spec with (A := (isq r * #a)%O) (B := #(2^s)) in L; try assumption; try lia; [|now apply nn_isq|apply nn_ofz; lia|apply inv_1; [lia|exact I4]|apply inv_2; [lia|exact I5] ].
  destruct L as (L1 & L2 & L3 & L4). rewrite !Z.shiftl_mul_pow2 by lia. set (d := 2^(P - Z.of_nat n)). assert (Hd : 0 < d) by (apply Z.pow_pos_nonneg; lia).
  assert (NA := nn_isq r a S2).
  assert (Ed : (2^Z.to_nat P = 2^n * Z.to_nat d)%nat).
  { unfold d. replace (Z.to_nat P) with (n + Z.to_nat (P - Z.of_nat n))%nat by lia. rewrite Nat.pow_add_r. f_equal. apply Nat2Z.inj. rewrite Z2Nat.id by lia. rewrite Nat2Z.inj_pow, Z2Nat.id by lia. reflexivity. }
  assert (exists u1 u2, u1 = s * fst t /\ u2 = s * snd t /\ 0 <= u1 /\ 0 <= u2 /\ Lw P #(2^s) u1 /\ Uw P #(2^s) u2) as (u1 & u2 & <- & <- & U1 & U2 & U3 & U4).
  { exists (s * fst t), (s * snd t). split; [reflexivity|]. split; [reflexivity|]. destruct T as [->|(T1 & T2 & T3 & T4)].
    - change (2^0) with 1. split; [lia|]. split; [lia|]. unfold Lw, Uw. rewrite pw_1. split; apply ole_refl.
    - split; [nia|]. split; [nia|]. split; [now apply Lw_pow|now apply Uw_pow]. }
  split; [nia|]. split; [nia|]. unfold Lw, Uw, Lo, Hi in *. rewrite !Z2Nat.inj_add, !Z2Nat.inj_mul, !pw_add, !(pw_mul φ) by nia. rewrite !Ed, !pw_mul in *.
  apply (ole_pw _ _ (Z.to_nat d)) in L3; [|nn]. apply (ole_pw _ _ (Z.to_nat d)) in L4; [|now apply nn_pw]. rewrite (pw_dist (pw φ (Z.to_nat q1))) in L3. rewrite (pw_dist (pw φ (Z.to_nat q2))) in L4. split.
  - eapply ole_trans; [|exact L3]. apply ole_mul; [nn|nn|apply ole_refl|exact U3].
  - eapply ole_trans; [exact L4|]. apply ole_mul; [nn|nn|apply ole_refl|exact U4].
Qed.
Definition mkCon P n lo hi : option Con := let D := Z.shiftl 1 P in let k := Z.log2 lo + 1 in
  match lga P (Z.to_nat P) false 2 0 (0,0) with None => None | Some t =>
  match lga P n false 3 1 t, lga P n false 7 2 t, lga P n true lo k t, lga P n true hi k t with
  | Some (h1,h2), Some (s1,s2), Some (b1,_), Some (_,b2) =>
    if (0 <=? P) && (0 <? lo) && (lo <=? hi) then Some {| cP := P; cD := D; t1 := fst t; t2 := snd t; h1 := h1; h2 := h2; s1 := s1; s2 := s2; b1 := b1 - 3*D; b2 := b2 - 3*D |} else None
  | _, _, _, _ => None end end.
Lemma mkCon_ok P n lo hi C : mkCon P n lo hi = Some C -> Ok C lo hi.
Proof.
  unfold mkCon. intro K. destruct (lga P (Z.to_nat P) false 2 0 (0,0)) as [ [u1 u2]|] eqn:E0; [|discriminate]. set (k := Z.log2 lo + 1) in *. clearbody k.
  apply lga_ok in E0 as (A1 & A2 & A3 & A4); [|now left]. replace (isq false * #2)%O with (#2) in * by reflexivity.
  assert (T : forall s, s = 0 \/ (0 <= fst (u1,u2) /\ 0 <= snd (u1,u2) /\ Lw P #2 (fst (u1,u2)) /\ Uw P #2 (snd (u1,u2)))) by (intros; right; auto).
  destruct (lga P n false 3 1 _) as [ [h1 h2]|] eqn:E1; [|discriminate]. apply lga_ok in E1 as (B1 & B2 & B3 & B4); [|apply T]. replace (isq false * #3)%O with (#3) in * by reflexivity.
  destruct (lga P n false 7 2 _) as [ [s1 s2]|] eqn:E2; [|discriminate]. apply lga_ok in E2 as (C1 & C2 & C3 & C4); [|apply T]. replace (isq false * #7)%O with (#7) in * by reflexivity.
  destruct (lga P n true lo k _) as [ [b1 z1]|] eqn:E3; [|discriminate]. apply lga_ok in E3 as (D1 & _ & D3 & _); [|apply T]. cbn [isq] in *.
  destruct (lga P n true hi k _) as [ [z2 b2]|] eqn:E4; [|discriminate]. apply lga_ok in E4 as (_ & F2 & _ & F4); [|apply T]. cbn [isq] in *.
  destruct (_ && _) eqn:Q; [|discriminate]. rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt in Q. destruct Q as [ [Q1 Q2] Q3]. assert (K' := f_equal (fun o => match o with Some x => x | None => C end) K). cbn beta iota in K'. subst C. clear K.
  constructor; cbn [cP cD t1 t2 FibStack3Rf.h1 FibStack3Rf.h2 FibStack3Rf.s1 FibStack3Rf.s2 FibStack3Rf.b1 FibStack3Rf.b2 fst snd]; try assumption; [apply Z.shiftl_1_l|..]; rewrite Z.sub_add; assumption.
Qed.
