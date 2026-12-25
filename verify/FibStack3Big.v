From BusyCoq Require Import FibBig FibStack3Rf FibStack3Seg FibStack3Tab.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** The reader's functions on machine words *)
Definition vp (i:BZ*BZ) := (val (fst i), val (snd i)).
(* the constants: 2^P with P = 54 w, and 2^(P+1) *)
Record CB := { w : nat; d2 : BZ; bt1 : BZ; bt2 : BZ; bh1 : BZ; bh2 : BZ; bs1 : BZ; bs2 : BZ; bb1 : BZ; bb2 : BZ }.
Definition cv c := {| cP := wz (w c); cD := 2^wz (w c); t1 := val (bt1 c); t2 := val (bt2 c); h1 := val (bh1 c); h2 := val (bh2 c); s1 := val (bs1 c); s2 := val (bs2 c); b1 := val (bb1 c); b2 := val (bb2 c) |}.
Ltac vals := cbn [cv cP cD t1 t2 h1 h2 s1 s2 b1 b2 fst snd vp] in *; repeat progress rewrite ?bleb_ok, ?bltb_ok, ?beqb_ok, ?badd_ok, ?bmin_ok, ?bmul_ok, ?bopp_ok, ?bshl_ok, ?ofz_ok, ?bshr_ok, ?bdiv6_ok, ?bmod3_ok in *.
Definition mo {A} (f:A -> Z) (r:option (A*bool)) := match r with Some (m,p) => Some (f m,p) | None => None end.
Definition pvB m := negb (bmod3 m =? 0).
Lemma pvB_ok m : pvB m = pv (val m).
Proof. unfold pvB, pv. now vals. Qed.
Section Ops.
Variable (c : CB).
Notation C := (cv c).
Hypothesis (D2 : val (d2 c) = 2 * 2^wz (w c)).
Local Notation "'!' z" := (ofz z) (at level 5, format "! z") : B_scope.
Definition upsB e m p (i:BZ*BZ) : option (BZ*bool) := let (i1,i2) := i in let M := bshl (w c) m in let j2 := (i2 + e)%B in
  if (j2 <=? M)%B then Some (m,p) else let M2 := (M + d2 c)%B in
  if (if (M + e <=? i1)%B then (j2 <=? M2)%B else false) then Some ((m + !1)%B, negb (xorb p (pvB m))) else
  if (if (M2 + e <=? i1)%B then (j2 <=? M2 + bt1 c)%B else false) then Some ((m + !2)%B, xorb p (pvB (m + !2)%B)) else
  if (if (M2 + bt2 c + e <=? i1)%B then (j2 <=? M2 + d2 c)%B else false) then Some ((m + !3)%B, negb p) else None.
Lemma upsB_ok e m p i : mo val (upsB e m p i) = ups C (val e) (val m) p (vp i).
Proof.
  destruct i as [i1 i2]. unfold upsB, ups. rewrite pvB_ok. vals. rewrite pvB_ok. vals. rewrite D2.
  repeat match goal with |- context[?a <=? ?b] => destruct (a <=? b) end; cbn [mo andb]; vals; rewrite ?pvB_ok; vals; reflexivity.
Qed.
Definition fineB e l (i:BZ*BZ) := let (i1,i2) := i in let M := bshl (w c) (l + !1)%B in let j2 := (i2 + e)%B in
  if (j2 <=? M)%B then true else let M2 := (M + d2 c)%B in
  if (if (M + e <=? i1)%B then (j2 <=? M2)%B else false) then true else if (M2 + e <=? i1)%B then (j2 <=? M2 + bt1 c)%B else false.
Lemma fineB_ok e l i : fineB e l i = fine C (val e) (val l) (vp i).
Proof.
  destruct i as [i1 i2]. unfold fineB, fine. vals. rewrite D2. repeat match goal with |- context[?a <=? ?b] => destruct (a <=? b) end; reflexivity.
Qed.
Fixpoint zerosB n e l p q i := match n with O => None | S n => if eqb p (pvB l) then Some ((l + !1)%B, negb q) else if fineB e l i then zerosB n e (l + !1)%B true (negb q) i else None end.
Lemma zerosB_ok e i : forall n l p q, mo val (zerosB n e l p q i) = zeros C (val e) n (val l) p q (vp i).
Proof.
  induction n as [|n IH]; intros l p q; [reflexivity|]. cbn [zerosB zeros]. rewrite pvB_ok, fineB_ok. destruct (eqb p _); [cbn [mo]; now vals|]. destruct (fine _ _ _ _); [|reflexivity]. rewrite IH. now vals.
Qed.
Definition rdB e m p i q k := match upsB e m p i with Some (l,p) => zerosB 3 e l p q k | None => None end.
Lemma rdB_ok e m p i q k : mo val (rdB e m p i q k) = rd C (val e) (val m) p (vp i) q (vp k).
Proof. unfold rdB, rd. rewrite <-upsB_ok. destruct (upsB e m p i) as [ [l p1]|]; [apply zerosB_ok|reflexivity]. Qed.

Variables (g : BZ).
Definition cellB := (BZ*BZ*BZ*bool)%type.
Definition vc (x:cellB) : cell := let '(a,b,l,p) := x in (val a, val b, val l, p).
Definition rowB := (BZ*BZ*(unit -> list BZ))%type.
Definition vr (r:rowB) : row := let '(q,d,qs) := r in (val q, val d, fun _ => map val (qs tt)).
(* A >= x + f, where f is the part of A - x above 2^P *)
Definition tstB A B s x := let a := (A - x)%B in let f := bshl (w c) (bshr (w c) a) in if (s <? a - f)%B then (s <? f + bshl (w c) !1 - (B - x))%B else false.
Lemma tstB_ok A B s x : tstB A B s x = tst C (val A) (val B) (val s) (val x).
Proof.
  unfold tstB, tst. vals. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by (unfold wz; lia). rewrite (Z.mul_comm (2^wz (w c)) 1), Z.mul_1_l, (Z.mul_comm (2^wz (w c))). now destruct (_ <? _).
Qed.
Fixpoint updB A B s (fl:list bool) (qs:list BZ) : list bool := match fl, qs with b::fl, x::qs => (if b then true else tstB A B s x) :: updB A B s fl qs | _, _ => [] end.
Lemma updB_ok A B s : forall fl qs, updB A B s fl qs = upd C (val A) (val B) (val s) fl (map val qs).
Proof. induction fl as [|b fl IH]; intros [|x qs]; try reflexivity. cbn [updB upd map]. now rewrite IH, tstB_ok. Qed.
Fixpoint coversB n k y1 y2 (fl:list bool) (rs:list rowB) {struct rs} := if forallb (fun b => b) fl then true else match n, rs with
  | S n, (q,d,qs)::rs => if (q <? k)%B then coversB (S n) k y1 y2 fl rs else let A := (q*y1)%B in coversB n k y1 y2 (updB A (A + q*(y2-y1))%B (q*g+k*d)%B fl (qs tt)) rs
  | _, _ => false end.
Lemma coversB_ok k y1 y2 : forall rs n fl, coversB n k y1 y2 fl rs = covers C (val g) n (val k) (val y1) (val y2) fl (map vr rs).
Proof.
  induction rs as [|[ [q d] qs] rs IH]; intros n fl; [destruct n; reflexivity|]. destruct n as [|n]; [reflexivity|]. cbn [coversB covers map vr]. vals. rewrite !IH, updB_ok. vals.
  replace (val q * val y1 + val q * (val y2 - val y1)) with (val q * val y2) by ring. reflexivity.
Qed.
Variables (cs : list cellB) (c0 : BZ).
Definition findB v y1 y2 := let z := bdiv6 (bshr (w c) (y1 - c0 - bshl (w c) !(3*v))%B) in let s := bshl (w c) (!6*z+!(3*v))%B in
  let u1 := (y1-s-g)%B in let u2 := (y2-s+g)%B in
  match List.find (fun x:cellB => let '(a,b,_,_) := x in if (a <=? u1)%B then (u2 <=? b)%B else false) cs with Some x => Some (z,x) | None => None end.
Lemma leb_ext a b x y : (a <= b <-> x <= y) -> (a <=? b) = (x <=? y).
Proof. intro K. apply eq_true_iff_eq. now rewrite !Z.leb_le. Qed.
Lemma ltb_ext a b x y : (a < b <-> x < y) -> (a <? b) = (x <? y).
Proof. intro K. apply eq_true_iff_eq. now rewrite !Z.ltb_lt. Qed.
Lemma findB_ok v y1 y2 : match findB v y1 y2 with Some (z,x) => Some (val z, vc x) | None => None end = FibStack3Tab.find C (map vc cs) (val c0) (val g) v (val y1) (val y2).
Proof.
  unfold findB, FibStack3Tab.find. cbv zeta. set (z := bdiv6 _). assert (Ez : Z.shiftr (val y1 - val c0 - 3*v*cD C) (cP C) / 6 = val z).
  { unfold z. vals. rewrite Z.shiftr_div_pow2 by (unfold wz; lia). do 3 f_equal. ring. }
  rewrite Ez. clearbody z. clear Ez. induction cs as [|x l IH]; [reflexivity|]. cbn [List.find map].
  match goal with |- context[if ?b then Some x else _] => replace b with (fitc (val g) (val y1 - 3*(2*val z+v)*cD C) (val y2 - 3*(2*val z+v)*cD C) (vc x)) end; [destruct (fitc _ _ _ _); [reflexivity|exact IH]|].
  destruct x as [ [ [a b] m] p]. unfold fitc. cbn [vc cl ch]. vals. set (K := 2^wz (w c)). replace (3*(2*val z+v)*K) with (K * (6*val z + 3*v)) by ring. set (t := K * _). clearbody t.
  rewrite (leb_ext (val a) _ (val a + val g) (val y1 - t)) by lia. now destruct (_ <=? _).
Qed.
Definition onlyB v y1 y2 z (x:cellB) := let s := bshl (w c) (!6*z+!(3*v))%B in let u1 := (y1-s+g)%B in let u2 := (y2-s-g)%B in let '(_,_,l,p) := x in
  forallb (fun x:cellB => let '(a,b,l',p') := x in if (u2 <? a)%B then true else if (b <? u1)%B then true else if (l' =? l)%B then eqb p' p else false) cs.
Lemma onlyB_ok v y1 y2 z x : onlyB v y1 y2 z x = only C (map vc cs) (val g) v (val y1) (val y2) (val z) (vc x).
Proof.
  unfold onlyB, only. destruct x as [ [ [a0 b0] l0] p0]. cbn [vc clv cp]. induction cs as [|x l IH]; [reflexivity|]. cbn [forallb map]. rewrite IH. f_equal. clear IH.
  destruct x as [ [ [a b] m] p]. unfold fit. cbn [vc cl ch clv cp]. vals. set (K := 2^wz (w c)). replace (3*(2*val z+v)*K) with (K * (6*val z + 3*v)) by ring. set (t := K * _). clearbody t.
  rewrite (ltb_ext _ (val a) (val y2 - t) (val a + val g)) by lia. rewrite (ltb_ext (val b) _ (val b - val g) (val y1 - t)) by lia. destruct (_ <? _); [reflexivity|]. destruct (_ <? _); [reflexivity|]. now destruct (_ =? _).
Qed.
Definition RSB := (BZ*bool*fac*BZ)%type.
Definition vs (s:RSB) : RS := let '(m,p,f,i) := s in (val m,p,f,val i).
Definition jumpB v (rs:list rowB) (s:RSB) i k y1 y2 z1 z2 : option RSB := let '(m,p,f,i0) := s in
  match findB v y1 y2 with None => None | Some (z,(_,_,l,p')) =>
  if (if facb f then if eqb p p' then if (m =? l + !6*z + !(3*v))%B then (i0 =? i - !1)%B else false else false else false) then
  match findB v z1 z2 with None => None | Some (z',x) =>
  if (if onlyB v z1 z2 z' x then coversB 6 k y1 y2 (map (fun _:cellB => false) cs) rs else false) then let '(_,_,l',p') := x in Some ((l' + !6*z' + !(3*v))%B, p', F1, (i + !3*k - !1)%B) else None end else None end.
Lemma jumpB_ok v rs s i k y1 y2 z1 z2 : match jumpB v rs s i k y1 y2 z1 z2 with Some s => Some (vs s) | None => None end =
  jump C (map vc cs) (val c0) (val g) v (map vr rs) (vs s) (val i) (val k) (val y1) (val y2) (val z1) (val z2).
Proof.
  unfold jumpB, jump. destruct s as [ [ [m p] f] i0]. cbn [vs]. rewrite <-!findB_ok. destruct (findB v y1 y2) as [ [z [ [ [a b] l] p'] ]|]; [|reflexivity]. cbn [vc clv cp]. vals.
  replace (val l + 6*val z + 3*v) with (val l + 3*(2*val z+v)) by ring.
  assert (E : forall (A:Type) (u:A) (a1 a2 a3 a4:bool) (r:A), (if (if a1 then if a4:bool then if a3:bool then a2:bool else false else false else false) then r else u) = (if a1 && a2 && a3 && a4 then r else u)) by (intros A u a1 a2 a3 a4 r; destruct a1, a2, a3, a4; reflexivity).
  rewrite E. destruct (_ && _ && _ && _); [|reflexivity]. destruct (findB v z1 z2) as [ [z' x]|]; [|reflexivity]. rewrite onlyB_ok, coversB_ok, !map_map.
  assert (E' : forall (A:Type) (u:A) (a1 a2:bool) (r:A), (if (if a1:bool then a2:bool else false) then r else u) = (if a1 && a2 then r else u)) by (intros A u a1 a2 r; destruct a1, a2; reflexivity). rewrite E'.
  destruct (_ && _); [|reflexivity]. destruct x as [ [ [a' b'] l'] q']. cbn [vs vc clv cp]. vals. do 2 f_equal. f_equal. f_equal. ring.
Qed.
End Ops.
