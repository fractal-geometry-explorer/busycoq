From BusyCoq Require Import BigUint FibBig GoldenLog FibStack3Rf FibStack3Seg FibStack3Big FibStack3Log.
From Coq Require Import ZArith Uint63 Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Notation "$ z" := (FibBig.ofz z) (at level 5, z at level 4, format "$ z") : B_scope.

(** ** The logarithms on machine words *)
(* shift by n bits *)
Definition bsr n x := match x with Bp a => if 0 <=? n then Bp (shrb (Uint63.of_Z (n mod 54)) (shrw (Z.to_nat (n / 54)) a)) else FibBig.ofz (Z.shiftr (val x) n) | _ => FibBig.ofz (Z.shiftr (val x) n) end.
Lemma bsr_ok n x : val (bsr n x) = Z.shiftr (val x) n.
Proof.
  Local Transparent val.
  destruct x as [a|a]; cbn [bsr]; [|apply ofz_ok]. destruct (Z.leb_spec 0 n) as [Hn|Hn]; [|apply ofz_ok]. cbn [val]. rewrite Z.shiftr_div_pow2 by exact Hn.
  pose proof (Z.div_mod n 54 ltac:(lia)) as D. pose proof (Z.mod_pos_bound n 54 ltac:(lia)) as M. pose proof (Z.div_pos n 54 Hn ltac:(lia)).
  assert (E : to_Z (Uint63.of_Z (n mod 54)) = n mod 54) by (rewrite of_Z_spec, Z.mod_small; [reflexivity|change wB with (2^63); lia]).
  rewrite shrb_ok, E, shrw_ok, Z.div_div by (rewrite ?E; try apply Z.pow_nonzero; try apply Z.pow_pos_nonneg; unfold wz; lia). f_equal. rewrite <-Z.pow_add_r by (unfold wz; lia). f_equal. unfold wz. lia.
Qed.
Global Opaque bsr val.
(* 2^Q *)
Definition bp2 Q := if 0 <=? Q then bshl (Z.to_nat (Q / 54)) (FibBig.ofz (2^(Q mod 54))) else FibBig.ofz (Z.shiftl 1 Q).
Lemma bp2_ok Q : val (bp2 Q) = Z.shiftl 1 Q.
Proof.
  unfold bp2. destruct (Z.leb_spec 0 Q) as [Hn|Hn]; [|apply ofz_ok]. rewrite bshl_ok, ofz_ok, Z.shiftl_mul_pow2, Z.mul_1_l by exact Hn.
  pose proof (Z.div_mod Q 54 ltac:(lia)) as D. pose proof (Z.mod_pos_bound Q 54 ltac:(lia)) as M. pose proof (Z.div_pos Q 54 Hn ltac:(lia)).
  rewrite <-Z.pow_add_r by (unfold wz; lia). f_equal. unfold wz. lia.
Qed.
Ltac vals := repeat progress rewrite ?bleb_ok, ?bltb_ok, ?beqb_ok, ?badd_ok, ?bmin_ok, ?bmul_ok, ?bopp_ok, ?bshl_ok, ?ofz_ok, ?bsr_ok, ?bp2_ok in *.
Fixpoint lgB n Q i1 i2 lo hi : option (Z*Z) :=
  let b := (bp2 Q + i2 <=? lo)%B in
  let l := if b then bsr Q (lo * i1)%B else lo in
  let h := if b then (bsr Q (hi * i2)%B + $1)%B else hi in
  let r := if b then 1 else 0 in
  match n with
  | O => if (bp2 Q <=? l)%B && (h <=? bp2 (Q+1))%B then Some (r, r+2) else None
  | S n' => match lgB n' (Q-1) (bsr 1 i1) (bsr 1 i2 + $1)%B (bsr (Q+1) (l*l)%B) (bsr (Q+1) (h*h)%B + $1)%B with
    | Some (a,b) => let r := if r =? 0 then 0 else Z.shiftl 1 (Z.of_nat n) in Some (r+a, r+b) | None => None end
  end.
Lemma if_val (b:bool) x y : val (if b then x else y) = if b then val x else val y. Proof. now destruct b. Qed.
Lemma lgB_ok n : forall Q i1 i2 lo hi, lgB n Q i1 i2 lo hi = lg n Q (val i1) (val i2) (val lo) (val hi).
Proof.
  induction n as [|n IH]; intros Q i1 i2 lo hi; cbn [lgB lg]; cbv zeta; rewrite ?IH; vals; rewrite !if_val; vals; [|reflexivity].
  assert (E : Z.shiftl 2 Q = Z.shiftl 1 (Q+1)) by (change 2 with (Z.shiftl 1 1) at 1; rewrite Z.shiftl_shiftl, (Z.add_comm 1 Q) by lia; reflexivity). now rewrite E.
Qed.
Definition inv_okB Q i := let a := bp2 Q in let i' := FibBig.ofz i in let b := (i' + $1)%B in (0 <=? i) && (i' <=? a)%B && (b <=? a)%B && ($0 <? a*a - a*i' - i'*i')%B && ($0 <? b*b + a*b - a*a)%B.
Lemma inv_okB_ok Q i : inv_okB Q i = inv_ok Q i.
Proof. unfold inv_okB, inv_ok. cbv zeta. vals. reflexivity. Qed.
Definition st_okB (r:bool) Q a s l := let u := FibBig.ofz (Z.shiftl a Q) in let t := FibBig.ofz (Z.shiftl l s) in let t' := FibBig.ofz (Z.shiftl (l+1) s) in (0 <=? l) && (0 <=? a) &&
  (if r then let v := ($5*(u*u))%B in ($0 <? v - t*t)%B && ($0 <? t'*t' - v)%B else (t <=? u)%B && (u <=? t')%B).
Lemma st_okB_ok r Q a s l : st_okB r Q a s l = st_ok r Q a s l.
Proof. unfold st_okB, st_ok. cbv zeta. vals. reflexivity. Qed.
Definition lgaB P n (r:bool) a s (t:Z*Z) : option (Z*Z) := let Q := Z.of_nat n + 40 in let i := inv Q in let l := start r Q a s in
  if (Z.of_nat n <=? P) && (0 <=? s) && inv_okB Q i && st_okB r Q a s l then
  match lgB n Q (FibBig.ofz i) (FibBig.ofz (i+1)) (FibBig.ofz l) (FibBig.ofz (l+1)) with Some (r1,r2) => Some (Z.shiftl r1 (P - Z.of_nat n) + s * fst t, Z.shiftl r2 (P - Z.of_nat n) + s * snd t) | None => None end else None.
Lemma lgaB_ok P n r a s t : lgaB P n r a s t = lga P n r a s t.
Proof. unfold lgaB, lga. cbv zeta. rewrite inv_okB_ok, st_okB_ok, lgB_ok, !ofz_ok. reflexivity. Qed.
Definition mkConB P n lo hi : option Con := let D := Z.shiftl 1 P in let k := Z.log2 lo + 1 in
  match lgaB P (Z.to_nat P) false 2 0 (0,0) with None => None | Some t =>
  match lgaB P n false 3 1 t, lgaB P n false 7 2 t, lgaB P n true lo k t, lgaB P n true hi k t with
  | Some (h1,h2), Some (s1,s2), Some (b1,_), Some (_,b2) =>
    if (0 <=? P) && (0 <? lo) && (lo <=? hi) then Some {| cP := P; cD := D; t1 := fst t; t2 := snd t; h1 := h1; h2 := h2; s1 := s1; s2 := s2; b1 := b1 - 3*D; b2 := b2 - 3*D |} else None
  | _, _, _, _ => None end end.
Lemma mkConB_ok P n lo hi C : mkConB P n lo hi = Some C -> Ok C lo hi.
Proof. intro K. apply (mkCon_ok P n). rewrite <-K. unfold mkCon, mkConB. cbv zeta. rewrite lgaB_ok. destruct (lga P (Z.to_nat P) _ _ _ _); [|reflexivity]. now rewrite !lgaB_ok. Qed.
