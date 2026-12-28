(* 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA, reduced to one evaluation: [halts_if] says that it halts if the check
   [run d] answers [Halt].  A compiled Lean run and a C++ program put the halt in phase 15,932,931,654, so d = 29 should
   do, but that evaluation is NOT done here: the zero block grows to 9.3 * 10^9 binary digits.
   A phase starts at [cfg z s T], a stack s and a zero block 0^z.  It needs z mod 4 and the near end of s, and turns
   4h more 0s into 6h more, so 2^(n+1) h more 0s become 2 * 3^n h more after n phases with the same stack ([ok]). *)
From BusyCoq Require Import Individual62.
From Coq Require Import Lia ZArith NArith List String.
Import ListNotations.
Set Default Goal Selector "!".

Definition tm := Eval compute in (TM_from_str "1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA").
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation blank := (const S0).
Open Scope list.
Open Scope nat.
Open Scope sym.

(** * One phase, for every length of the zero block *)
Ltac run n := intros; apply evstep_c_spec; exists n; reflexivity.
Ltac same := apply evstep_refl'; repeat rewrite lpow_add'; repeat (lia || f_equal).

Lemma pairs (a:Sym) n X : [a;a]^^n *> X = [a]^^(2*n) *> X.
Proof. induction n; [reflexivity|]. replace (2*S n) with (S (S (2*n))) by lia. cbn [lpow]. rewrite !Str_app_assoc, IHn. reflexivity. Qed.
Lemma split_run (a:Sym) n m X : [a]^^(n+m) *> X = [a]^^n *> [a]^^m *> X.
Proof. now rewrite lpow_add'. Qed.

Lemma B_right n L R : L {{B}}> [1]^^n *> R -->* L <* [0]^^n {{B}}> R.
Proof. shift_rule. run 1%nat. Qed.
Lemma A_right n L R : L {{A}}> [1]^^n *> R -->* L <* [1]^^n {{A}}> R.
Proof. shift_rule. run 1%nat. Qed.
Lemma F_left n L R : L <* [1;1]^^n {{F}}> [1;1;0] *> R -->* L {{F}}> [1;1;0] *> [1;1]^^n *> R.
Proof.
  revert R. induction n; intros R; [finish|].
  cbn [lpow]. rewrite Str_app_assoc.
  eapply evstep_trans with (c' := L <* [1;1]^^n {{F}}> [1;1;0] *> [1;1] *> R); [run 8|].
  follow IHn. rewrite Str_app_assoc, lpow_shift'. finish.
Qed.
Lemma back n L : L <* [1]^^(2*n+6) {{A}}> blank -->* L {{F}}> [1;1;0] *> [1]^^(2*n+5) *> blank.
Proof.
  replace (2*n+6) with (4+2*S n) by lia. rewrite split_run, <- pairs.
  eapply evstep_trans with (c' := L <* [1;1]^^(S n) {{F}}> [1;1;0] *> [1]^^3 *> blank); [run 8|].
  follow F_left. rewrite pairs. same.
Qed.
Lemma sweep n L : L <* [0]^^4 <* [1]^^(2*n+6) {{A}}> blank -->* L <* [1]^^(2*n+12) {{A}}> blank.
Proof.
  follow back.
  eapply evstep_trans with (c' := L <* [1]^^7 {{A}}> [1]^^(2*n+5) *> blank); [run 17|].
  follow A_right. same.
Qed.
Lemma sweeps j : forall n L, L <* [0]^^(4*j) <* [1]^^(2*n+6) {{A}}> blank -->* L <* [1]^^(2*n+6+6*j) {{A}}> blank.
Proof.
  induction j; intros n L; [same|].
  replace (4*S j) with (4+4*j) by lia. rewrite (split_run 0 4).
  follow sweep. replace (2*n+12) with (2*(n+3)+6) by lia. follow IHj. same.
Qed.

(* From 0^(4k+11) or 0^(4k+13) to the moment the head reaches the stack. *)
Definition W (r3:bool) := if r3 then [0;1;1;0] else [1;1;0;1;1;0].
Definition q_in (r3:bool) := if r3 then B else D.
Definition low (r3:bool) := if r3 then 11 else 13.
Lemma entry r3 k a L :
  (a >> L) <* [0]^^(4*k+low r3) {{B}}> blank -->* L {{q_in r3}}> (a :: W r3) *> [1]^^(6*k+19) *> blank.
Proof.
  replace (4*k+low r3) with (10+(4*k+(low r3-10))) by (destruct r3; cbn; lia).
  rewrite (split_run 0 10), (split_run 0 (4*k)).
  eapply evstep_trans with (c' := (a >> L) <* [0]^^(low r3-10) <* [0]^^(4*k) <* [1]^^(2*7+6) {{A}}> blank); [run 156|].
  follow sweeps. replace (2*7+6+6*k) with (2*(7+3*k)+6) by lia. follow back.
  replace (2*(7+3*k)+5) with (6*k+19) by lia.
  destruct r3; [run 4|run 6].
Qed.

(** ** The phase end: a walk in the stack, on cells *)
Inductive out A := Fail | Halt | Go (a:A).
Arguments Fail {A}. Arguments Halt {A}. Arguments Go {A} a.

(* Run on the cells [l] left of the head and [u] from the head on, until [u] is used up. *)
Fixpoint walk f (l u:list Sym) q : out (list Sym * Q) :=
  match f, u with
  | O, _ => Fail
  | _, [] => Go (l,q)
  | S f, a::u =>
    match tm (q,a) with
    | None => Halt
    | Some (w,R,q') => walk f (w::l) u q'
    | Some (w,L,q') => match l with [] => Fail | b::l => walk f l (b::w::u) q' end
    end
  end.
Lemma walk_spec T X f : forall l u q,
  match walk f l u q with
  | Fail => True
  | Halt => halts tm ((l *> T) {{q}}> u *> X)
  | Go (l',q') => (l *> T) {{q}}> u *> X -->* (l' *> T) {{q'}}> X
  end.
Proof.
  induction f; intros l u q; [exact I|]. destruct u as [|a u]; cbn [walk]; [finish|].
  destruct (tm (q,a)) as [[[w d] q']|] eqn:E.
  - assert (H: forall l1 u1, (l *> T) {{q}}> (a::u) *> X -->* (l1 *> T) {{q'}}> u1 *> X ->
      match walk f l1 u1 q' with
      | Fail => True
      | Halt => halts tm ((l *> T) {{q}}> (a::u) *> X)
      | Go (l',q') => (l *> T) {{q}}> (a::u) *> X -->* (l' *> T) {{q'}}> X
      end).
    { intros l1 u1 H. specialize (IHf l1 u1 q'). destruct (walk f l1 u1 q') as [| |[l' q'']]; [exact I| |].
      - eapply halts_evstep; eassumption.
      - eapply evstep_trans; eassumption. }
    destruct d.
    + destruct l as [|b l]; [exact I|]. apply H. apply evstep_one. exact (step_left E).
    + apply H. apply evstep_one. exact (step_right E).
  - apply halted_halts. exact E.
Qed.

Fixpoint ones (l:list Sym) := match l with S1::l => let (n,l) := ones l in (S n,l) | _ => (O,l) end.
Lemma ones_spec T l : let (n,l') := ones l in l *> T = [1]^^n *> l' *> T.
Proof. induction l as [|[] l IH]; cbn; [reflexivity..|]. destruct (ones l). cbn. now rewrite IH. Qed.

Definition fuel := N.to_nat 100000.
(* Walks in the stack, and passes over the block 1^(6k+c) right of them; nothing depends on k. *)
Fixpoint drive f l u q c : out (list Sym * nat) :=
  match f with O => Fail | S f =>
  match walk fuel l u q with
  | Fail => Fail
  | Halt => Halt
  | Go (l,B) => Go (l,c)
  | Go (l,A) =>
    let (e,l) := ones l in let t := c+e in
    if 6 <=? t then drive f ([1]^^(t mod 2) ++ l) [1;1;0] F (2*(t/2)-1)%nat else Fail
  | Go _ => Fail
  end end.
Lemma drive_spec T k f : forall l u q c,
  match drive f l u q c with
  | Fail => True
  | Halt => halts tm ((l *> T) {{q}}> u *> [1]^^(6*k+c) *> blank)
  | Go (l',c') => (l *> T) {{q}}> u *> [1]^^(6*k+c) *> blank -->* (l' *> T) <* [0]^^(6*k+c') {{B}}> blank
  end.
Proof.
  induction f; intros l u q c; [exact I|]. cbn [drive].
  pose proof (walk_spec T ([1]^^(6*k+c) *> blank) fuel l u q) as H.
  destruct (walk fuel l u q) as [| |[l1 q1]]; [exact I|exact H|].
  destruct q1; try exact I.
  2: { follow H. follow B_right. finish. }
  pose proof (ones_spec T l1) as H1. destruct (ones l1) as [e l2].
  destruct (Nat.leb_spec 6 (c+e)) as [Hc|]; [|exact I].
  set (l3 := [1]^^((c+e) mod 2) ++ l2). set (c3 := (2*((c+e)/2)-1)%nat).
  assert (H2: (l *> T) {{q}}> u *> [1]^^(6*k+c) *> blank -->* (l3 *> T) {{F}}> [1;1;0] *> [1]^^(6*k+c3) *> blank).
  { assert (3 <= (c+e)/2) by (apply (Nat.div_le_lower_bound _ 2); lia).
    pose proof (Nat.div_mod_eq (c+e) 2). follow H. follow A_right. rewrite H1, lpow_add'.
    replace (6*k+c+e) with ((2*(3*k+(c+e)/2-3)+6)+(c+e) mod 2) by lia. rewrite split_run.
    follow back. subst l3 c3. rewrite Str_app_assoc.
    replace (2*(3*k+(c+e)/2-3)+5) with (6*k+(2*((c+e)/2)-1))%nat by lia. finish. }
  specialize (IHf l3 [1;1;0] F c3). destruct (drive f l3 [1;1;0] F c3) as [| |[l' c']]; [exact I| |].
  - eapply halts_evstep; eassumption.
  - eapply evstep_trans; eassumption.
Qed.

(** * Stacks as runs [1^k 0^m], the nearest first, above any tape *)
Definition stack := list (N*N).
Fixpoint den (s:stack) T : side :=
  match s with [] => T | (k,m)::s => [1]^^(N.to_nat k) *> [0]^^(N.to_nat m) *> den s T end.
Definition cfg z s T := den s T <* [0]^^(N.to_nat z) {{B}}> blank.

Definition push (a:Sym) (s:stack) : stack :=
  match a, s with
  | S1, (k,m)::s => (N.succ k,m)::s
  | S1, [] => [(1,0)]
  | S0, (0,m)::s => (0,N.succ m)::s
  | S0, _ => (0,1)::s
  end%N.
Definition cells (s:stack) := flat_map (fun '(k,m) => [1]^^(N.to_nat k) ++ [0]^^(N.to_nat m)) s.
Definition join z (s:stack) := match s with (0,m)::s => (z+m,s) | _ => (z,s) end%N.
Definition glue k m (s:stack) : stack :=
  match m, s with 0, (p,m)::s => (k+p,m)::s | _, _ => (k,m)::s end%N.

Lemma push_den a s T : den (push a s) T = a >> den s T.
Proof. destruct a, s as [|[[|k] m] s]; cbn; rewrite ?N2Nat.inj_succ, ?Pos2Nat.inj_succ; reflexivity. Qed.
Lemma pushes_den l s T : den (fold_right push s l) T = l *> den s T.
Proof. induction l; cbn [fold_right]; [reflexivity|]. now rewrite push_den, IHl. Qed.
Lemma cells_den s T : cells s *> T = den s T.
Proof. induction s as [|[k m] s IH]; [reflexivity|].
  change (cells ((k,m)::s)) with (([1]^^(N.to_nat k) ++ [0]^^(N.to_nat m)) ++ cells s). now rewrite !Str_app_assoc, IH. Qed.
Lemma den_app s s' T : den (s++s') T = den s (den s' T).
Proof. induction s as [|[k m] s IH]; cbn; [|rewrite IH]; reflexivity. Qed.
Lemma cut_den j s T : den (firstn j s) (den (skipn j s) T) = den s T.
Proof. now rewrite <- den_app, firstn_skipn. Qed.
Lemma glue_den k m s T : den (glue k m s) T = den ((k,m)::s) T.
Proof. destruct m, s as [|[p' m'] s]; try reflexivity. cbn. now rewrite N2Nat.inj_add, split_run. Qed.
Lemma join_cfg z s h T : let (z',s') := join z s in cfg (z'+h) s' T = cfg (z+h) s T.
Proof.
  destruct s as [|[[|k] m] s]; cbn [join]; try reflexivity. unfold cfg. cbn [den lpow N.to_nat Str_app].
  rewrite lpow_add', <- N2Nat.inj_add. replace (z+m+h)%N with (z+h+m)%N by lia. reflexivity.
Qed.

(** ** The two usual phase ends: they never pass the four nearest 0s *)
Lemma eat j : forall i a L R,
  (0 >> [1]^^(2+(2*j+i)) *> L) {{B}}> 0 >> [1]^^a *> 0 >> R -->*
  (0 >> [1]^^(2+i) *> L) {{B}}> 0 >> [1]^^(2*j+a) *> 0 >> R.
Proof.
  induction j; intros i a L R; [same|].
  replace (2+(2*S j+i)) with (4+(2*j+i)) by lia.
  eapply evstep_trans with (c' := (0 >> [1]^^(2+(2*j+i)) *> L) {{B}}> 0 >> [1]^^(2+a) *> 0 >> R); [run 8|].
  follow IHj. same.
Qed.
Lemma top3 j k L :
  ([1]^^(2*j+4) *> [0]^^4 *> L) <* [0]^^(4*k+11) {{B}}> blank -->* ([1]^^(2*j+12) *> L) <* [0]^^(6*k+19) {{B}}> blank.
Proof.
  replace (2*j+4) with (S (2+(2*j+1%nat))) by lia. set (Z := [0]^^4 *> L).
  eapply evstep_trans; [apply (entry true k 1 ([1]^^(2+(2*j+1%nat)) *> Z))|].
  eapply evstep_trans with (c' := (0 >> [1]^^(2+(2*j+1%nat)) *> Z) {{B}}> 0 >> [1]^^2 *> 0 >> [1]^^(6*k+19) *> blank); [run 1%nat|].
  follow eat. subst Z.
  eapply evstep_trans with (c' := ([1]^^5 *> L) {{A}}> [1]^^4 *> [1]^^(2*j+2) *> 0 >> [1]^^(6*k+19) *> blank); [run 19|].
  follow A_right. follow A_right.
  set (M := [1]^^(2*j+2) *> [1]^^4 *> [1]^^5 *> L).
  eapply evstep_trans with (c' := (1 >> M) {{B}}> [1]^^(6*k+19) *> blank); [run 1%nat|].
  follow B_right. subst M. change (1 >> ?t) with ([1]^^1%nat *> t). same.
Qed.
Lemma top1 j k L :
  ([1]^^(2*j+4) *> [0]^^4 *> L) <* [0]^^(4*k+13) {{B}}> blank -->*
  ([1]^^6 *> [0]^^(2*j+2) *> [1]^^6 *> L) <* [0]^^(6*k+19) {{B}}> blank.
Proof.
  replace (2*j+4) with (S (S (2+(2*j+0%nat)))) by lia. set (Z := [0]^^4 *> L).
  eapply evstep_trans; [apply (entry false k 1 ([1]^^(S (2+(2*j+0%nat))) *> Z))|]. set (Y := [1]^^(6*k+19) *> blank).
  eapply evstep_trans with (c' := (0 >> [1]^^(2+(2*j+0%nat)) *> Z) {{B}}> 0 >> [1]^^2 *> 0 >> [1;1;0] *> Y); [run 6|].
  follow eat. subst Z.
  eapply evstep_trans with (c' := ([0]^^2 *> [1]^^6 *> L) {{B}}> [1]^^(2*j+2) *> 0 >> [1;1;0] *> Y); [run 15|].
  follow B_right. replace ([0]^^(2*j+2) *> [0]^^2 *> [1]^^6 *> L) with ([0]^^2 *> [0]^^(2*j+2) *> [1]^^6 *> L)
    by (rewrite !lpow_add'; do 2 f_equal; lia).
  eapply evstep_trans with (c' := ([1]^^6 *> [0]^^(2*j+2) *> [1]^^6 *> L) {{B}}> Y); [run 8|].
  apply B_right.
Qed.

(** * One phase *)
Definition slow j k r3 (s:stack) : out (N*stack) :=
  match cells (firstn j s) with
  | [] => Fail
  | a::l =>
    match drive 1000 l (a::W r3) (q_in r3) 19 with
    | Fail => Fail
    | Halt => Halt
    | Go (l,c) => Go (join (6*k+N.of_nat c) (fold_right push (skipn j s) l))
    end
  end.
Definition phase '(z,s) : out (N*stack) :=
  match (match z with Npos (xI (xI _)) => Some true | Npos (xI (xO _)) => Some false | _ => None end) with
  | None => Fail
  | Some r3 =>
    if (z <? 11)%N || (negb r3 && (z <? 13)%N) then Fail else
    let k := N.shiftr (z - if r3 then 11 else 13) 2 in
    let usual := match s with (a,m)::_ => N.even a && (4 <=? a)%N && (4 <=? m)%N | [] => false end in
    match s, usual with
    | (a,m)::s, true => Go (6*k+19, if r3 then glue (a+8) (m-4) s else (6,a-2)::glue 6 (m-4) s)%N
    | _, _ => match slow 4 k r3 s with Fail => slow 200 k r3 s | o => o end
    end
  end%bool.

(* What an answer [o] about [n] phases from [x] means: it also holds for 2^(n+1) h more 0s and any tape below.
   The zero blocks are kept in any type [Y] with values [v] in N. *)
Definition ok {Y} (v:Y->N) (n:N) (x:Y*stack) (o:out (Y*stack)) := forall h T,
  match o with
  | Fail => True
  | Halt => halts tm (cfg (v (fst x)+2^(n+1)*h) (snd x) T)
  | Go y => exists T', cfg (v (fst x)+2^(n+1)*h) (snd x) T -->* cfg (v (fst y)+2*3^n*h) (snd y) T'
  end.
Notation id := (fun z:N => z).

Lemma slow_ok j k (r3:bool) z s : z = (4*k + if r3 then 11 else 13)%N -> ok id 1 (z,s) (slow j k r3 s).
Proof.
  intros -> h T. unfold slow.
  pose proof (cells_den (firstn j s) (den (skipn j s) T)) as H. rewrite cut_den in H.
  destruct (cells (firstn j s)) as [|a l]; [exact I|].
  assert (H0 : cfg ((4*k + if r3 then 11 else 13)+2^(1+1)*h) s T -->*
    (l *> den (skipn j s) T) {{q_in r3}}> (a::W r3) *> [1]^^(6*N.to_nat (k+h)+19) *> blank).
  { unfold cfg. rewrite <- H. 
    replace (N.to_nat _) with (4*N.to_nat (k+h)+low r3) by (destruct r3; cbn [low]; lia). apply entry. }
  pose proof (drive_spec (den (skipn j s) T) (N.to_nat (k+h)) 1000 l (a::W r3) (q_in r3) 19) as H1.
  destruct (drive _ _ _ _ _) as [| |[l' c]]; [exact I|eapply halts_evstep; eassumption|].
  pose proof (join_cfg (6*k+N.of_nat c) (fold_right push (skipn j s) l') (2*3^1*h) T) as H2.
  destruct (join _ _) as [z' s']. exists T. cbn [fst snd]. rewrite H2. follow H0. follow H1.
  unfold cfg. rewrite pushes_den. same.
Qed.

Lemma phase_ok x : ok id 1 x (phase x).
Proof.
  destruct x as [z s]. unfold phase.
  set (r := match z with Npos (xI (xI _)) => Some true | Npos (xI (xO _)) => Some false | _ => None end).
  assert (Hr : match r with Some true => (z mod 4 = 3)%N | Some false => (z mod 4 = 1)%N | None => True end).
  { subst r. destruct z as [|[[]|[]|]]; try exact I; lia. }
  destruct r as [r3|]; [|intros h T; exact I].
  destruct ((z <? 11)%N || (negb r3 && (z <? 13)%N))%bool eqn:Hz; [intros h T; exact I|].
  rewrite N.shiftr_div_pow2. change (2^2)%N with 4%N. set (k := ((z - if r3 then 11 else 13)/4)%N).
  assert (E : z = (4*k + if r3 then 11 else 13)%N) 
    by (apply Bool.orb_false_elim in Hz; destruct Hz as [H1 H2]; apply N.ltb_ge in H1; subst k;
        destruct r3; [lia|apply N.ltb_ge in H2; lia]).
  clearbody k. clear Hr Hz.
  assert (G : ok id 1 (z,s) (match slow 4 k r3 s with Fail => slow 200 k r3 s | o => o end)).
  { pose proof (slow_ok 4 k r3 z s E). destruct (slow 4 k r3 s); auto using slow_ok. }
  destruct s as [|[a m] s]; [exact G|].
  destruct (N.even a && (4 <=? a)%N && (4 <=? m)%N)%bool eqn:Hu; [|exact G]. clear G.
  apply andb_prop in Hu. destruct Hu as [Hu Hm]. apply andb_prop in Hu. destruct Hu as [He Ha].
  apply N.even_spec in He. destruct He as [j He].
  apply N.leb_le in Ha, Hm.
  intros h T. exists T. cbn [fst snd]. unfold cfg. subst z.
  replace (den ((a,m)::s) T) with ([1]^^(2*(N.to_nat j-2)+4) *> [0]^^4 *> [0]^^(N.to_nat (m-4)) *> den s T)
    by (cbn [den]; rewrite lpow_add';
        replace (4+N.to_nat (m-4)) with (N.to_nat m) by lia; f_equal; f_equal; lia).
  destruct r3.
  - replace (N.to_nat (4*k+11+2^(1+1)*h)) with (4*N.to_nat (k+h)+11) by lia. follow top3. rewrite glue_den. cbn [den]. same.
  - replace (N.to_nat (4*k+13+2^(1+1)*h)) with (4*N.to_nat (k+h)+13) by lia. follow top1. cbn [den]. rewrite glue_den. cbn [den]. same.
Qed.

(** * Leaps: n phases on the low n+1 binary digits, then 2 * 3^n times the rest is given back *)
Definition andthen {X Y} (o:out X) (f:X -> out Y) := match o with Fail => Fail | Halt => Halt | Go x => f x end.
Lemma andthen_ok {Y} (v:Y->N) n m (x:Y*stack) (o:out (Y*stack)) f :
  ok v n x o -> (forall y, ok v m y (f y)) -> ok v (n+m) x (andthen o f).
Proof.
  intros H1 H2 h T. specialize (H1 (2^m*h)%N T).
  replace (2^(n+1)*(2^m*h))%N with (2^(n+m+1)*h)%N in H1 by (rewrite !N.pow_add_r; lia).
  destruct o as [| |y]; cbn [andthen]; [exact I|exact H1|]. destruct H1 as [T1 H1].
  specialize (H2 y (3^n*h)%N T1).
  replace (2^(m+1)*(3^n*h))%N with (2*3^n*(2^m*h))%N in H2 by (rewrite !N.pow_add_r; lia).
  destruct (f y) as [| |y2]; [exact I|eapply halts_evstep; eassumption|].
  destruct H2 as [T2 H2]. exists T2. follow H1. follow H2.
  replace (2*3^m*(3^n*h))%N with (2*3^(n+m)*h)%N by (rewrite !N.pow_add_r; lia). finish.
Qed.
Fixpoint go n x := match n with O => Go x | S n => andthen (phase x) (go n) end.
Lemma go_ok n : forall x, ok id (N.of_nat n) x (go n x).
Proof.
  induction n; intros x.
  - intros h T. exists T. cbn [N.of_nat]. replace (2^(0+1))%N with (2*3^0)%N by reflexivity. finish.
  - replace (N.of_nat (S n)) with (1+N.of_nat n)%N by lia. apply andthen_ok; [apply phase_ok|exact IHn].
Qed.

(* The big numbers: any type with these operations.  [split] may leave more than n digits in the low part. *)
Record arith := {
  num :> Type; val : num -> N; of : N -> num; mul : num -> num -> num;
  addd : num -> num -> num; split : N -> num -> num*num;
  of_val x : val (of x) = x;
  mul_val x y : val (mul x y) = (val x * val y)%N;
  addd_val x y : val (addd x y) = (val x + 2 * val y)%N;
  split_val n z : let (y,q) := split n z in val z = (val y + 2^n * val q)%N }.

Section Leaps.
Variable X : arith.
Notation okx := (ok (val X)).
Definition small n (x:X*stack) : out (X*stack) := andthen (go n (val X (fst x),snd x)) (fun '(z,s) => Go (of X z,s)).
Lemma small_ok n x : okx (N.of_nat n) x (small n x).
Proof.
  intros h T. pose proof (go_ok n (val X (fst x),snd x) h T) as H. unfold small.
  destruct (go _ _) as [| |[z s]]; cbn in *; [exact I|exact H|]. now rewrite of_val.
Qed.
Definition cut n p (f:X*stack -> out (X*stack)) (x:X*stack) : out (X*stack) :=
  let (y,q) := split X (n+1) (fst x) in andthen (f (y,snd x)) (fun '(z,s) => Go (addd X z (mul X p q),s)).
Lemma cut_ok n p f x : val X p = (3^n)%N -> (forall y, okx n y (f y)) -> okx n x (cut n p f x).
Proof.
  intros Hp Hf h T. unfold cut. pose proof (split_val X (n+1) (fst x)) as E.
  destruct (split X (n+1) (fst x)) as [y q]. specialize (Hf (y,snd x) (val X q+h)%N T). cbn [fst snd] in Hf.
  replace (val X (fst x)+2^(n+1)*h)%N with (val X y+2^(n+1)*(val X q+h))%N by lia.
  destruct (f (y,snd x)) as [| |[z s]]; cbn [andthen fst snd] in *; [exact I|exact Hf|].
  destruct Hf as [T' Hf]. exists T'. rewrite addd_val, mul_val, Hp.
  replace (val X z+2*(3^n*val X q)+2*3^n*h)%N with (val X z+2*3^n*(val X q+h))%N by lia. exact Hf.
Qed.
(* Only the nearest runs are kept in memory. *)
Definition trim (x:X*stack) : X*stack := (fst x, firstn (N.to_nat 100000) (snd x)).
Lemma trim_ok n x o : okx n (trim x) o -> okx n x o.
Proof.
  intros H h T. specialize (H h (den (skipn (N.to_nat 100000) (snd x)) T)). unfold cfg in H.
  cbn [trim fst snd] in H. rewrite cut_den in H. exact H.
Qed.

(* 3^(32*2^(d-1)), ..., 3^32 *)
Fixpoint pows d : list X := match d with
  | O => [] | S d => match pows d with [] => [of X (3^32)] | p::ps => mul X p p::p::ps end end%N.
Lemma pows_S d : exists p, pows (S d) = p::pows d /\ val X p = (3^(32*2^N.of_nat d))%N.
Proof.
  induction d as [|d [p [E H]]]; [eexists; split; [reflexivity|apply of_val]|].
  exists (mul X p p). split; [cbn [pows] in *; now rewrite E|].
  rewrite mul_val, H, <- N.pow_add_r. f_equal. rewrite Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.
Fixpoint leaps d (ps:list X) (x:X*stack) : out (X*stack) := match d, ps with
  | O, _ => small 32 x
  | S d, p::ps => let n := (32*2^N.of_nat d)%N in
    andthen (cut n p (leaps d ps) (if d =? 14 then trim x else x)) (cut n p (leaps d ps))
  | _, [] => Fail
  end.
Lemma leaps_ok d : forall x, okx (32*2^N.of_nat d) x (leaps d (pows d) x).
Proof.
  induction d as [|d IH]; intros x; [apply small_ok|].
  destruct (pows_S d) as [p [E H]]. rewrite E. cbn [leaps].
  replace (32*2^N.of_nat (S d))%N with (32*2^N.of_nat d+32*2^N.of_nat d)%N
    by (rewrite Nat2N.inj_succ, N.pow_succ_r'; lia).
  apply andthen_ok; [|intros y; now apply cut_ok].
  destruct (d =? 14); [apply trim_ok|]; now apply cut_ok.
Qed.

(* 32*2^d phases from blank tape. *)
Definition run d := leaps d (pows d) (of X 11, [(14,2000)])%N.
Lemma start : c0 -->* cfg 11 [(14,2000)%N] blank.
Proof.
  unfold cfg. cbn [den]. replace ([0]^^(N.to_nat 2000) *> blank) with blank by (symmetry; apply lpow_all0; solve_const0_eq).
  change (N.to_nat 11) with 11. change (N.to_nat 14) with 14. esx.
Qed.
Theorem halts_if d : run d = Halt -> halts tm c0.
Proof.
  intros H. pose proof (leaps_ok d (of X 11, [(14,2000)%N]) 0%N blank) as K. unfold run in H. rewrite H in K.
  cbn [fst snd] in K. rewrite of_val, N.mul_0_r, N.add_0_r in K. exact (halts_evstep _ _ _ K start).
Qed.
End Leaps.

(* The operations on N.  At least 64 are left in the low part, so that a phase can start from it. *)
Program Definition arithN := {|
  num := N; val x := x; of x := x; mul := N.mul; addd x y := (x + 2*y)%N;
  split n z := let q := N.shiftr (z-64) n in (z - N.shiftl q n, q)%N |}.
Next Obligation.
  rewrite N.shiftl_mul_pow2, N.shiftr_div_pow2. pose proof (N.Div0.mul_div_le (z-64) (2^n)). lia.
Qed.

(* The check does find halts: 1^14 0^Z B>, a start of the machine's own shape, halts in phase 220. *)
Definition Z0 := 2467935147916755435337625334137099029907334282785653761892540909653%N.
Example halts_from_Z0 T : halts tm (cfg Z0 [(14,2000)%N] T).
Proof.
  assert (H : go 220 (Z0,[(14,2000)%N]) = Halt) by (vm_compute; reflexivity).
  pose proof (go_ok 220 (Z0,[(14,2000)%N]) 0%N T) as K. rewrite H in K.
  cbn [fst snd] in K. now rewrite N.mul_0_r, N.add_0_r in K.
Qed.

Print Assumptions halts_if.
