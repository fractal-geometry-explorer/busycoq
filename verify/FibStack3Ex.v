From BusyCoq Require Import FibStack3 GoldenLog FibStack3Num FibStack3Rd FibStack3Rf FibStack3Tie FibStack3Run FibStack3Pro.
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
