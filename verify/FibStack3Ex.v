From BusyCoq Require Import FibStack3 BigUint FibBig GoldenLog FibStack3Num FibStack3Rd FibStack3Rf FibStack3Seg FibStack3Big FibStack3Tie FibStack3Run FibStack3Pro.
From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** The first rounds, on exact numbers *)
Definition xst := (Z*Z*Z*Z*list Z*Z)%type.
Definition XI (t:xst) := let '(m,v0,v1,j,r,T0) := t in v0 = V m /\ v1 = V (m+1) /\ 0 <= m /\ 1 <= j /\ T0 = sm r /\ pz r.
Definition xstep (t:xst) : option xst := let '(m,v0,v1,j,r,T0) := t in let w1 := v0+v1+2 in let v3 := v1+w1+2 in
  if v0+2 <=? j then Some (m+1,v1,w1,j-v0-1,r++[T0+j],2*T0+j) else
  if j <? v0 then if 2 <=? m then let b := 3*T0+j+v0-2 in let c := 4*T0+2*j+v1-1 in Some (m,v0,v1,j+2,r++[b;c],T0+b+c) else None else
  match r with [] => None | a::r => let R := T0 - a in
  if j =? v0 then if 1 <=? m then let b := T0+v0+v1+2 in let c := R+b+a+v0+2 in Some (m+1,v1,w1,a+1,r++[b;c],R+b+c) else None else
  let b := T0+v0+1 in
  if (1 <=? m) && (a+2 <=? v1) then let c := 3*(T0+v0)+3*R+a+v1+1 in let d := T0+1+b+c+v0+2 in Some (m+1,v1,w1,1,a+1::r++[b;c;d],T0+1+b+c+d) else
  let c := 2*T0+v0+1 in
  if (v1+2 <=? a) && (a+3 <=? v3) then let d := 6*(T0+v0)+6*R+4*a+v0+5 in Some (m+1,v1,w1,1,a+1::r++[b;c;d],T0+1+b+c+d) else
  if (1 <=? m) && (v3+1 <=? a) && (a+2 <=? 2*v3) && (3 <=? v1) then let d := 4*T0+2*v0+1-v1 in let N := 24*T0-2*a+12*v0+6-3*v1 in let t := T0+1+b+c+d in
    let y := 2*N+t+v1-1 in let z := 2*N+2*t+v1+v0+3 in Some (m+1,v1,w1,3,a+1::r++[b;c;d;y;z],t+y+z) else None end.
Definition XD (t:xst) := let '(m,_,_,j,r,_) := t in DT m j r.
Lemma list_eq2 (a b a' b':Z) l : a = a' -> b = b' -> l ++ [a;b] = l ++ [a';b']. Proof. now intros -> ->. Qed.
Lemma xstep_ok t t' : XI t -> xstep t = Some t' -> XI t' /\ (XD t' -> XD t).
Proof.
  destruct t as [ [ [ [ [m v0] v1] j] r] T0]. intros (E0 & E1 & Hm & Hj & ES & Hr) K. unfold xstep in K. cbv zeta in K.
  pose proof (V_ge m) as W0. pose proof (V_ge (m+1)) as W1. pose proof (V_rec m Hm) as W2. pose proof (V_rec1 m Hm) as W3. pose proof (V_S m Hm) as W4. pose proof (sm_pz r Hr) as Sr. rewrite <-E0, <-E1 in *.
  assert (W2' : v0 + v1 + 2 = V (m+1+1)) by (replace (m+1+1) with (m+2) by lia; lia).
  destruct (v0+2 <=? j) eqn:Q1; [|destruct (j <? v0) eqn:Q2; [|destruct r as [|a R]; [discriminate|destruct (j =? v0) eqn:Q3] ] ]; rewrite ?Z.leb_le, ?Z.leb_gt, ?Z.ltb_lt, ?Z.ltb_ge, ?Z.eqb_eq, ?Z.eqb_neq in *.
  - apply some_inj in K. subst t'. split; [|rewrite ES, E0; apply t_up; try assumption; lia]. unfold XI. rewrite sm_app. cbn [fold_right]. repeat (split; [lia|]). pzs.
  - destruct (2 <=? m) eqn:M; [|discriminate]. apply Z.leb_le in M. apply some_inj in K. subst t'.
    pose proof (t_climb (m-2) r ltac:(lia) Hr j) as T. replace (m-2+2) with m in T by lia. replace (m-2+1) with (m-1) in T by lia.
    pose proof (V_rec1 (m-2) ltac:(lia)) as R1. replace (m-2+3) with (m+1) in R1 by lia. replace (m-2+2) with m in R1 by lia. replace (m-2+1) with (m-1) in R1 by lia. pose proof (V_ge (m-1)). rewrite <-?E0, <-?E1 in *.
    specialize (T ltac:(lia)). cbv zeta in T. split; [unfold XI; rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|].
    unfold XD. intro G. apply T. refine (eq_ind _ (DT m (j+2)) G _ _). apply list_eq2; lia.
  - destruct (1 <=? m) eqn:M; [|discriminate]. apply Z.leb_le in M. apply some_inj in K. subst t'. cbn [fold_right] in ES, Sr. assert (HR : pz R) by now inversion Hr. assert (Ha : 0 <= a) by now inversion Hr. pose proof (sm_pz R HR).
    pose proof (t_eat (m-1) R ltac:(lia) HR a Ha) as T. replace (m-1+1) with m in T by lia. replace (m-1+2) with (m+1) in T by lia. rewrite <-E0, <-E1 in T. cbv zeta in T.
    split; [unfold XI; rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|]. unfold XD. intro G. rewrite Q3. apply T. refine (eq_ind _ (DT (m+1) (a+1)) G _ _). apply list_eq2; lia.
  - cbn [fold_right] in ES, Sr. assert (HR : pz R) by now inversion Hr. assert (Ha : 0 <= a) by now inversion Hr. pose proof (sm_pz R HR). assert (Ej : j = v0+1) by lia.
    replace (T0 - a) with (sm R) in K by lia. rewrite ES in K. clear Sr.
    destruct ((1 <=? m) && (a+2 <=? v1)) eqn:Q; [|destruct ((v1+2 <=? a) && _) eqn:Q'; [|destruct ((1 <=? m) && _ && _ && _) eqn:Q''; [|discriminate] ] ]; apply some_inj in K; subst t'.
    + rewrite !andb_true_iff, !Z.leb_le in Q.
      pose proof (t_bump (m-1) R ltac:(lia) HR a Ha) as T. replace (m-1+1) with m in T by lia. replace (m-1+2) with (m+1) in T by lia. rewrite <-E0, <-E1 in T. specialize (T ltac:(lia)). cbv zeta in T.
      split; [unfold XI; cbn [fold_right]; rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|]. unfold XD. rewrite Ej. exact T.
    + rewrite !andb_true_iff, !Z.leb_le in Q'.
      pose proof (t_mid m R Hm HR a) as T. rewrite <-E0, <-E1 in T. specialize (T ltac:(lia) ltac:(lia)). cbv zeta in T.
      split; [unfold XI; cbn [fold_right]; rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|]. unfold XD. rewrite Ej. exact T.
    + rewrite !andb_true_iff, !Z.leb_le in Q''.
      pose proof (t_upper (m-1) R a ltac:(lia) HR) as T. replace (m-1+1) with m in T by lia. replace (m-1+2) with (m+1) in T by lia. replace (m-1+4) with (m+3) in T by lia. rewrite <-E0, <-E1 in T.
      specialize (T ltac:(lia) ltac:(lia) ltac:(lia)). cbv zeta in T.
      split; [unfold XI; cbn [fold_right]; rewrite sm_app; cbn [fold_right]; repeat (split; [lia|]); pzs; lia|]. unfold XD. rewrite Ej. exact T.
Qed.
Fixpoint itn {A} (f:A -> option A) n x := match n with O => Some x | S n => match f x with Some y => itn f n y | None => None end end.
Lemma xiter n : forall t t', XI t -> itn xstep n t = Some t' -> XI t' /\ (XD t' -> XD t).
Proof.
  induction n as [|n IH]; intros t t' I K; cbn [itn] in K; [apply some_inj in K; subst; auto|]. destruct (xstep t) as [t1|] eqn:E; [|discriminate].
  destruct (xstep_ok _ _ I E) as [I1 G1]. destruct (IH _ _ I1 K) as [I2 G2]. auto.
Qed.
Lemma piter n : forall t t', itn pstep n t = Some t' -> PD t' -> PD t.
Proof.
  induction n as [|n IH]; intros t t' K; cbn [itn] in K; [apply some_inj in K; now subst|]. destruct (pstep t) as [t1|] eqn:E; [|discriminate].
  intro G. apply (pstep_ok _ _ E). now apply (IH _ t').
Qed.

(** ** Reading exact blocks *)
Fixpoint rx n m v0 v1 x (l:list Z) : option (Z*Z) := match n with O => None | S n => let w1 := v0+v1+2 in
  if v0+2 <=? x then rx n (m+1) v1 w1 (x-v0-1) l else
  match l with [] => if (1 <=? x) && (x <=? v0) then Some (m,x) else None | a::l' =>
  if x <? v0 then if (2 <=? m) && (1 <=? x) then rx n m v0 v1 (if eqb (Z.odd x) (Z.odd v0) then v0 else v0+1) l else None else
  if x =? v0 then if 1 <=? m then rx n (m+1) v1 w1 (a+1) l' else None else
  let v3 := v1+w1+2 in
  if (1 <=? m) && ((a+2 <=? v1) || ((v1+2 <=? a) && (a+3 <=? v3)) || ((v3+1 <=? a) && (a+2 <=? 2*v3))) then rx n (m+1) v1 w1 1 (a+1::l') else None end end.
Lemma rx_ok l0 : pz l0 -> forall n m x l m' x', 0 <= m -> pz l -> rx n m (V m) (V (m+1)) x l = Some (m',x') -> 0 <= m' /\ 1 <= x' <= V m' /\ (RD m' x' l0 -> RD m x (l++l0)).
Proof.
  intros H0. induction n as [|n IH]; intros m x l m' x' Hm Hl K; [discriminate|]. cbn [rx] in K.
  replace (V m + V (m+1) + 2) with (V (m+1+1)) in K by (replace (m+1+1) with (m+2) by lia; pose proof (V_rec m Hm); lia).
  destruct (V m + 2 <=? x) eqn:Q1; [apply Z.leb_le in Q1; apply IH in K as (K1 & K2 & K3); [|lia|exact Hl]; split; [exact K1|]; split; [exact K2|]; intro G; apply r_up; try assumption; [pzs|auto]|].
  apply Z.leb_gt in Q1. destruct l as [|a l].
  - destruct (_ && _) eqn:Q; [|discriminate]. apply some_inj in K. apply pair_equal_spec in K as [<- <-]. rewrite andb_true_iff, !Z.leb_le in Q. auto.
  - assert (Ha : 0 <= a) by now inversion Hl. assert (Hl' : pz l) by now inversion Hl. destruct (x <? V m) eqn:Q2; [|destruct (x =? V m) eqn:Q3].
    + destruct (_ && _) eqn:Q; [|discriminate]. rewrite andb_true_iff, !Z.leb_le in Q. apply Z.ltb_lt in Q2. apply IH in K as (K1 & K2 & K3); [|lia|exact Hl]. split; [exact K1|]. split; [exact K2|]. intro G.
      specialize (K3 G). pose proof (r_climb (m-2) ((a::l)++l0)) as T. replace (m-2+2) with m in T by lia. apply T; try lia; try exact K3. pzs.
    + apply Z.eqb_eq in Q3. destruct (1 <=? m) eqn:M; [|discriminate]. apply Z.leb_le in M. apply IH in K as (K1 & K2 & K3); [|lia|exact Hl']. split; [exact K1|]. split; [exact K2|]. intro G. subst x. cbn [List.app].
      pose proof (r_eats (m-1) a (l++l0)) as T. replace (m-1+2) with (m+1) in T by lia. replace (m-1+1) with m in T by lia. apply T; try lia; [pzs|auto].
    + apply Z.eqb_neq in Q3. apply Z.ltb_ge in Q2. destruct (_ && _) eqn:Q in K; [|discriminate]. pose proof (V_rec1 m Hm) as W3. assert (W2 : V (m+1+1) = V (m+2)) by (f_equal; lia).
      rewrite !andb_true_iff, !orb_true_iff, !andb_true_iff, !Z.leb_le in Q. destruct Q as [M Q].
      apply IH in K as (K1 & K2 & K3); [|lia|constructor; [lia|exact Hl'] ]. split; [exact K1|]. split; [exact K2|]. intro G. replace x with (V m + 1) by lia. cbn [List.app].
      pose proof (r_zero (m-1) a (l++l0)) as T. replace (m-1+2) with (m+1) in T by lia. replace (m-1+1) with m in T by lia. apply T; try lia; [pzs| |exact (K3 G)]. unfold ok_size. replace (m-1+1+1) with (m+1) by lia. replace (m-1+1+3) with (m+3) by lia. lia.
Qed.

(** ** The rounds on machine words *)
From Coq Require Import Uint63 List Bool.
Definition bodd x := match x with Bp (BigUintCons a _) | Bn (BigUintCons a _) => negb (is_even a) | _ => false end.
Lemma odd_limb a : negb (is_even a) = Z.odd (to_Z (a land mask)%uint63).
Proof.
  pose proof (is_even_spec a) as E. rewrite mask_spec, <-Z.bit0_odd, Z.mod_pow2_bits_low, Z.bit0_odd, Zodd_mod by lia.
  destruct (is_even a); rewrite E; reflexivity.
Qed.
Lemma bodd_ok x : bodd x = Z.odd (val x).
Proof.
  Local Transparent val.
  destruct x as [ [|a b]|[|a b] ]; try reflexivity; cbn [bodd val toZ]; rewrite ?Z.odd_opp, odd_limb, Z.odd_add, Z.odd_mul, andb_false_r, xorb_false_r; reflexivity.
Qed.
Definition bhalf x := match x with Bp a => Bp (shrb 1%uint63 a) | Bn a => bz (val x / 2) end.
Lemma bhalf_ok x : val (bhalf x) = val x / 2.
Proof. destruct x; cbn [bhalf]; [cbn [val]; now rewrite shrb_ok|apply bz_ok]. Qed.
Fixpoint len (a:BigUint) : nat := match a with BigUintNil => O | BigUintCons _ a => S (len a) end.
Lemma len_ok a : toZ a < 2^wz (len a).
Proof.
  induction a as [|x a IH]; [reflexivity|]. cbn [len toZ]. rewrite wz_S. pose proof (mask_spec x) as M. pose proof (Z.mod_pos_bound (to_Z x) (2^54) ltac:(lia)). rewrite <-M in *. nia.
Qed.
Definition widthB d e := match d with Bp a => if (bz (wz (len a)) <=? e)%B then bz 1 else bz (width (val d) (val e)) | _ => bz (width (val d) (val e)) end.
Lemma widthB_ok d e : val (widthB d e) = width (val d) (val e).
Proof.
  destruct d as [a|a]; cbn [widthB]; [|apply bz_ok]. rewrite bleb_ok, !bz_ok. destruct (Z.leb_spec (wz (len a)) (val e)) as [L|L]; rewrite bz_ok; [|reflexivity].
  unfold width. cbn [val]. pose proof (len_ok a) as K. pose proof (toZ_ge0 a). assert (0 <= wz (len a)) by (unfold wz; lia).
  destruct (Z.ltb_spec (Z.log2 (toZ a)) (val e)) as [W|W]; [reflexivity|]. destruct (Z.eq_dec (toZ a) 0) as [->|N]; [now rewrite Z.shiftr_0_l|].
  apply Z.log2_lt_pow2 in K; lia.
Qed.
Ltac vals := cbn [cv cP cD t1 t2 h1 h2 s1 s2 b1 b2 fst snd vp] in *; repeat progress rewrite ?bleb_ok, ?bltb_ok, ?beqb_ok, ?badd_ok, ?bmin_ok, ?bmul_ok, ?bopp_ok, ?bshl_ok, ?bz_ok, ?bshr_ok, ?bdiv6_ok, ?bmod3_ok, ?bodd_ok, ?bhalf_ok, ?widthB_ok in *.
Notation "$ z" := (bz z) (at level 5, z at level 4, format "$ z") : B_scope.
Definition xstB := (Z*BZ*BZ*BZ*list BZ*BZ)%type.
Definition vx (t:xstB) : xst := let '(m,v0,v1,j,r,T0) := t in (m,val v0,val v1,val j,map val r,val T0).
Definition omap {A B} (f:A -> B) o := match o with Some x => Some (f x) | None => None end.
Definition xstepB (t:xstB) : option xstB := let '(m,v0,v1,j,r,T0) := t in let w1 := (v0+v1+$2)%B in let v3 := (v1+w1+$2)%B in
  if (v0+$2 <=? j)%B then Some (m+1,v1,w1,(j-v0-$1)%B,r++[(T0+j)%B],($2*T0+j)%B) else
  if (j <? v0)%B then if 2 <=? m then let b := ($3*T0+j+v0-$2)%B in let c := ($4*T0+$2*j+v1-$1)%B in Some (m,v0,v1,(j+$2)%B,r++[b;c],(T0+b+ c)%B) else None else
  match r with [] => None | a::r => let R := (T0 - a)%B in
  if (j =? v0)%B then if 1 <=? m then let b := (T0+v0+v1+$2)%B in let c := (R+b+a+v0+$2)%B in Some (m+1,v1,w1,(a+$1)%B,r++[b;c],(R+b+ c)%B) else None else
  let b := (T0+v0+$1)%B in
  if (1 <=? m) && (a+$2 <=? v1)%B then let c := ($3*(T0+v0)+$3*R+a+v1+$1)%B in let d := (T0+$1+b+ c+v0+$2)%B in Some (m+1,v1,w1,($1)%B,(a+$1)%B::r++[b;c;d],(T0+$1+b+ c+d)%B) else
  let c := ($2*T0+v0+$1)%B in
  if (v1+$2 <=? a)%B && (a+$3 <=? v3)%B then let d := ($6*(T0+v0)+$6*R+$4*a+v0+$5)%B in Some (m+1,v1,w1,($1)%B,(a+$1)%B::r++[b;c;d],(T0+$1+b+ c+d)%B) else
  if (1 <=? m) && (v3+$1 <=? a)%B && (a+$2 <=? $2*v3)%B && ($3 <=? v1)%B then let d := ($4*T0+$2*v0+$1-v1)%B in let N := ($24*T0-$2*a+$12*v0+$6-$3*v1)%B in let t := (T0+$1+b+ c+d)%B in
    let y := ($2*N+t+v1-$1)%B in let z := ($2*N+$2*t+v1+v0+$3)%B in Some (m+1,v1,w1,($3)%B,(a+$1)%B::r++[b;c;d;y;z],(t+y+z)%B) else None end.
Ltac ifs := repeat match goal with |- context[if ?b then _ else _] => destruct b end; cbn [omap vx map]; rewrite ?map_app; cbn [map]; vals; try reflexivity.
Lemma xstepB_ok t : omap vx (xstepB t) = xstep (vx t).
Proof.
  destruct t as [ [ [ [ [m v0] v1] j] r] T0]. unfold xstepB, xstep, vx. cbv zeta. vals. destruct r as [|a r]; cbn [map]; vals; ifs.
Qed.
Lemma itn_map {A B} (h:A -> B) f g : (forall x, omap h (f x) = g (h x)) -> forall n x y, itn f n x = Some y -> itn g n (h x) = Some (h y).
Proof.
  intro H. induction n as [|n IH]; intros x y K; cbn [itn] in *; [congruence|]. rewrite <-H. destruct (f x) as [z|]; [|discriminate]. cbn [omap]. now apply IH.
Qed.
Fixpoint rxB n m v0 v1 x (l:list BZ) : option (Z*BZ) := match n with O => None | S n => let w1 := (v0+v1+$2)%B in
  if (v0+$2 <=? x)%B then rxB n (m+1) v1 w1 (x-v0-$1)%B l else
  match l with [] => if ($1 <=? x)%B && (x <=? v0)%B then Some (m,x) else None | a::l' =>
  if (x <? v0)%B then if (2 <=? m) && ($1 <=? x)%B then rxB n m v0 v1 (if eqb (bodd x) (bodd v0) then v0 else (v0+$1)%B) l else None else
  if (x =? v0)%B then if 1 <=? m then rxB n (m+1) v1 w1 (a+$1)%B l' else None else
  let v3 := (v1+w1+$2)%B in
  if (1 <=? m) && ((a+$2 <=? v1)%B || ((v1+$2 <=? a)%B && (a+$3 <=? v3)%B) || ((v3+$1 <=? a)%B && (a+$2 <=? $2*v3)%B)) then rxB n (m+1) v1 w1 ($1)%B ((a+$1)%B::l') else None end end.
Lemma rxB_ok n : forall m v0 v1 x l, omap (fun r => (fst r,val (snd r))) (rxB n m v0 v1 x l) = rx n m (val v0) (val v1) (val x) (map val l).
Proof.
  induction n as [|n IH]; intros m v0 v1 x l; [reflexivity|]. cbn [rxB rx]. cbv zeta. vals. destruct l as [|a l']; cbn [map]; vals;
  repeat match goal with |- context[if ?b then _ else _] => destruct b end; rewrite ?IH; cbn [omap map fst snd]; vals; reflexivity.
Qed.

Definition pstB := (Z*BZ*BZ*BZ*list BZ*BZ*BZ*BZ*bool*list segB)%type.
Definition vq (t:pstB) : pst := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in (m,val v0,val v1,val j,map val L,val e,val lo,val hi,s,map vg g).
Definition onesB e (nw:list nwt) := map (fun x => let '(f,i,q) := x in OneB f (e+$i)%B q) nw.
Definition pushB (t:pstB) m v0 v1 j L nw de d s' : option pstB := let '(_,_,_,_,_,e,lo,hi,_,g) := t in let w := widthB d e in
  if ($0 <? lo - w)%B && ($0 <? d)%B then Some (m,v0,v1,j,L,(e+$de)%B,(lo-w)%B,(hi+w)%B,s',rev_append (onesB e nw) g) else None.
Lemma pushB_ok t m v0 v1 j L nw de d s' : omap vq (pushB t m v0 v1 j L nw de d s') = push (vq t) m (val v0) (val v1) (val j) (map val L) nw de (val d) s'.
Proof.
  destruct t as [ [ [ [ [ [ [ [ [m1 u0] u1] j1] L1] e] lo] hi] s1] g]. unfold pushB, push. cbn [vq]. cbv zeta. vals. destruct (_ && _); [|reflexivity]. cbn [omap vq]. vals. do 2 f_equal.
  rewrite !rev_append_rev, map_app, map_rev. do 2 f_equal. unfold onesB, ones. rewrite map_map. apply map_ext. intros [ [f i] q]. cbn [vg]. now vals.
Qed.
Definition pstepB (t:pstB) : option pstB := let '(m,v0,v1,j,L,e,lo,hi,s,g) := t in
  let o := bodd in let w1 := (v0+v1+$2)%B in let v3 := (v1+w1+$2)%B in
  if (v0+$2 <=? j)%B then pushB t (m+1) v1 w1 (j-v0-$1)%B L [(F1,0,xorb s (o j))] 1 j (o j) else
  if (j <? v0)%B then let k := bhalf (v0+$1-j)%B in let q := negb (o v1) in let w := widthB v0 e in
    if (2 <=? m) && ($1 <=? k)%B && eqb (xorb s (o (j+v0)%B)) q then Some (m,v0,v1,(j+$2*k)%B,L,(e+$3*k)%B,lo,(hi+w)%B,s,ClmB e k q::g) else None else
  match L with [] => None | a::L =>
  if (j =? v0)%B then if (1 <=? m) && ($0 <=? a)%B then pushB t (m+1) v1 w1 (a+$1)%B L [(F1,0,xorb s (o (v0+v1)%B)); (F1,1,o v1)] 2 (a+$3*v0+$2*v1+$6)%B (o (a+v0)%B) else None else
  if (1 <=? m) && ($0 <=? a)%B && (a+$2 <=? v1)%B then pushB t (m+1) v1 w1 ($1)%B ((a+$1)%B::L) [(F1,0,xorb s (o (v0+$1)%B)); (F3,1,o (v0+v1+$1)%B); (F1,3,o (v0+v1+$1)%B)] 4 ($4*a+$9*v0+$2*v1+$8)%B (o v0) else
  if (v1+$2 <=? a)%B && (a+$3 <=? v3)%B then pushB t (m+1) v1 w1 ($1)%B ((a+$1)%B::L) [(F1,0,xorb s (o (v0+$1)%B)); (F1,1,o (v0+$1)%B); (F3,2,o (v0+$1)%B)] 4 ($4*a+$9*v0+$2*v1+$8)%B (o v0) else
  if (1 <=? m) && (v3+$1 <=? a)%B && (a+$2 <=? $2*v3)%B && ($3 <=? v1)%B then
    pushB t (m+1) v1 w1 ($3)%B ((a+$1)%B::L) [(F1,0,xorb s (o (v0+$1)%B)); (F1,1,o (v0+$1)%B); (F1,2,o (v1+$1)%B); (F7,3,true); (F1,6,o (v0+v1+$1)%B)] 7 ($8*a+$65*v0+$14*v1+$42)%B (o v0) else None end.
Lemma pstepB_ok t : omap vq (pstepB t) = pstep (vq t).
Proof.
  destruct t as [ [ [ [ [ [ [ [ [m v0] v1] j] L] e] lo] hi] s] g]. unfold pstepB, pstep. cbn [vq]. cbv zeta. vals. destruct L as [|a L]; cbn [map]; vals;
  repeat match goal with |- context[if ?b then _ else _] => destruct b end; rewrite ?pushB_ok; cbn [omap vq map vg]; vals; reflexivity.
Qed.
