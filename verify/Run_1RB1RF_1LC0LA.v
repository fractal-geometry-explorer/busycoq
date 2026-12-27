(* 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE: its halt as the halt of a checked program.

   The tape is a list of numbers, and each phase of the machine turns the list into the next one by a Collatz-like rule
   (first number times 4/3, residue mod 3 picks the case). [run] follows the machine from one block of the list to the next, for blocks of
   any length, and falls back to single token rules at the short end of the list.

   halts_of_run : run n init = Halt -> halts tm c0.     (no axioms)

   This file does NOT prove that the machine halts: the hypothesis is not evaluated here. An exact run outside Coq (C++, 26 December 2026)
   reaches the halt in the phase after phase 3,249,997, when the list has 42,852 large numbers of up to 1.3 million bits.
   Run_1RB1RF_1LC0LA_Phases.v has a program that does up to 24 phases at once; extracted to OCaml, it reaches the same halt from blank tape.

   The token rules are DeepMind's; they are proved here from the machine's table. *)
From BusyCoq Require Import Individual62.
Require Import String List PeanoNat NArith ZArith Lia ZifyN ZifyNat Zify.
Import ListNotations.
Open Scope string.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE").
Close Scope string.
Open Scope list.
Open Scope nat_scope.
Ltac Zify.zify_post_hook ::= Z.div_mod_to_equations.

(* A token is a run of 0s closed by a 1; each half tape is a list of tokens, nearest the head first. *)
Inductive T := z | o | t | h | f.
Inductive Md := Rm | Am | Bm.
Definition Cf := (Md * list T * list T)%type.
Definition wd x : list Sym := match x with z => [S1] | o => [S0;S1] | t => [S0;S0;S1] | h => [S0;S0;S0;S1] | f => [S0;S0;S0;S0;S1] end.
Fixpoint enc (l:list T) : side := match l with [] => const S0 | x::l => wd x *> enc l end.
Definition sem (c:Cf) : Q * tape := match c with
  | (Rm,l,r) => enc l {{F}}> enc r | (Am,l,r) => enc l <{{A}} enc r | (Bm,l,r) => enc l <{{B}} enc r end.
Definition up x := match x with z => Some o | o => Some t | t => Some h | _ => None end.
(* DeepMind's rules. The only halt is mode B on token t. *)
Definition step (c:Cf) : option Cf :=
  let two m l b r := match up b with Some b => Some (m,l,b::r) | None => None end in
  match c with
  | (Rm,l,[]) => Some (Bm,l,[o;o])
  | (Rm,z::l,z::o::r) => Some (Rm,z::t::l,r)
  | (Rm,z::l,z::z::o::r) => Some (Bm,o::l,t::r)
  | (Rm,l,[o]) => Some (Bm,z::l,[])
  | (Rm,l,o::b::r) => two Bm (z::l) b r
  | (Rm,l,t::r) => Some (Rm,z::o::l,r)
  | (Rm,l,[h]) => Some (Am,z::o::l,[])
  | (Rm,l,h::b::r) => two Am (z::o::l) b r
  | (Rm,l,f::r) => Some (Bm,l,o::o::z::r)
  | (Am,z::l,r) => Some (Rm,z::l,r)
  | (Am,[],t::r) => Some (Rm,[z],o::o::r)
  | (Am,t::l,t::r) => Some (Bm,l,o::o::o::r)
  | (Am,[o;z],t::r) => Some (Rm,[z],o::z::z::o::r)
  | (Am,o::z::o::l,t::r) => Some (Bm,l,o::o::z::z::o::r)
  | (Am,o::z::t::l,t::r) => Some (Rm,z::o::l,o::z::z::o::r)
  | (Am,o::o::l,t::r) => Some (Bm,l,o::o::z::o::r)
  | (Am,o::t::l,t::r) => Some (Rm,z::o::l,o::z::o::r)
  | (Bm,z::l,[]) => Some (Am,l,[])
  | (Bm,z::l,o::r) => Some (Am,l,t::r)
  | (Bm,z::l,t::r) => Some (Am,l,h::r)
  | (Bm,z::l,h::r) => Some (Am,l,f::r)
  | (Bm,[o;z],r) => Some (Rm,[z],o::z::r)
  | (Bm,o::z::o::l,r) => Some (Bm,l,o::o::z::r)
  | (Bm,o::z::t::l,r) => Some (Rm,z::o::l,o::z::r)
  | (Bm,o::o::l,r) => Some (Bm,l,o::o::r)
  | (Bm,o::t::l,r) => Some (Rm,z::o::l,o::r)
  | _ => None
  end.
Definition To c d := sem c -[tm]->* sem d.
Ltac brk H := repeat match type of H with context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate H end.
Ltac same := unfold sem; repeat f_equal; cbn; repeat rewrite <- const_unfold; reflexivity.
Ltac mrun := cbn [sem enc wd Str_app]; repeat first [apply evstep_refl | apply evstep_refl'; same | eapply evstep_step; [first [apply @step_left; reflexivity | apply @step_right; reflexivity] | cbn [move_left move_right tl hd]]].
Lemma sound c d : step c = Some d -> To c d.
Proof.
  destruct c as [[m l] r]; unfold step, up, To; intro H; destruct m; brk H; injection H as <-.
  all: mrun.
Qed.

Lemma To_refl c : To c c. Proof. apply evstep_refl. Qed.
Lemma To_trans a b c : To a b -> To b c -> To a c. Proof. unfold To; intros; eapply evstep_trans; eassumption. Qed.
Lemma To_step a b c : step a = Some b -> To b c -> To a c. Proof. intros; eapply To_trans; [apply sound|]; eassumption. Qed.
Fixpoint rep (w:list T) n l := match n with 0 => l | S n => w ++ rep w n l end.
Notation a := (rep [o;z;t]). Notation b := (rep [o;z]). Notation u := (rep [z;z;o;o]).
Lemma rep_add w m n l : rep w (m+n) l = rep w m (rep w n l).
Proof. induction m; cbn; congruence. Qed.
Lemma rep_comm w n l : rep w n (w++l) = w ++ rep w n l.
Proof. induction n; cbn; congruence. Qed.
Ltac go := cbn [rep app]; do 60 (first [solve [apply To_refl] | eapply To_step; [reflexivity|]]).
Ltac via H := eapply To_trans; [apply H|].

(* sweeps *)
Lemma sweepB n : forall l r, To (Bm,z::b (2*n) l,o::o::r) (Bm,z::l,o::o::u n r).
Proof.
  induction n; intros; [apply To_refl|]. replace (2*S n) with (2*n+2) by lia. rewrite rep_add.
  via IHn. replace (S n) with (1+n) by lia. rewrite rep_add. go.
Qed.
Lemma backR n : forall l r, To (Rm,z::l,o::z::o::o::u n r) (Rm,z::b (2*n) l,o::z::o::o::r).
Proof.
  induction n; intros; [apply To_refl|]. replace (2*S n) with (2*n+2) by lia. rewrite rep_add.
  eapply To_trans; [|apply IHn]. go.
Qed.
(* z B^N o X in mode R, with counter p: the state between two cycles inside a block *)
Definition V N p X F : Cf := (Rm,z::b N (o::X),u p F).
Lemma inD m p X F : To (V (2*(m+1)) (1+p) X F) (Bm,X,o::o::u (1+m) (t::o::u p F)).
Proof.
  unfold V. replace (2*(m+1)) with (1+(2*m+1)) by lia. rewrite rep_add, rep_add.
  eapply To_trans; [|eapply To_trans; [apply (sweepB m (o::z::o::X) (t::o::u p F))|go]]. go.
Qed.
Lemma inH m p X F : To (V (2*m+1) (1+p) X F) (Bm,z::o::X,o::o::u m (t::o::u p F)).
Proof.
  unfold V. replace (2*m+1) with (1+2*m) by lia. rewrite rep_add.
  eapply To_trans; [|apply sweepB]. go.
Qed.
Lemma cycsD j : forall m p k X F, To (V (2*(m+1)) (p+j) (a (k+j) X) F) (V (2*(m+1+2*j)) p (a k X) F).
Proof.
  induction j; intros. { rewrite !Nat.add_0_r. apply To_refl. }
  replace (p+S j) with (1+(p+j)) by lia. replace (k+S j) with (1+(k+j)) by lia. via inD.
  replace (2*(m+1+2*S j)) with (2*((m+2)+1+2*j)) by lia. eapply To_trans; [|apply IHj].
  eapply To_trans; [|eapply To_trans; [apply (backR (1+m) (o::a (k+j) X))|]]; [go|].
  unfold V. replace (2*(m+2+1)) with (4+2*(1+m)) by lia. rewrite (rep_add _ 4). go.
Qed.
Lemma cycsH j : forall m p k X F, To (V (2*m+1) (p+j) (a (k+2*j) X) F) (V (2*(m+3*j)+1) p (a k X) F).
Proof.
  induction j; intros. { rewrite !Nat.add_0_r. apply To_refl. }
  replace (p+S j) with (1+(p+j)) by lia. replace (k+2*S j) with (2+(k+2*j)) by lia. via inH.
  replace (2*(m+3*S j)+1) with (2*((m+3)+3*j)+1) by lia. eapply To_trans; [|apply IHj].
  eapply To_trans; [|eapply To_trans; [apply (backR m (b 3 (o::a (k+2*j) X)))|]]; [go|].
  unfold V. replace (2*(m+3)+1) with (4+(2*m+3)) by lia. rewrite (rep_add _ 4), (rep_add _ (2*m)). go.
Qed.
(* over a separator into the next block, and to the first return of its counter *)
Lemma sepOdd q Y r : To (Bm,z::b (2*q+1) (o::Y),o::o::r) (Bm,Y,o::o::u (q+1) r).
Proof. rewrite rep_add, (Nat.add_comm q), rep_add. via sweepB. go. Qed.
Lemma freshD j k Z r : To (Bm,a (1+k) Z,o::o::u j (z::o::o::r)) (Rm,z::b (4+2*j) (o::a k Z),r).
Proof. eapply To_trans; [|eapply To_trans; [apply (backR j (o::a k Z))|]]; [go|]. rewrite (rep_add _ 4). go. Qed.
Lemma freshH j k Z r : To (Bm,z::o::a (2+k) Z,o::o::u j (z::o::o::r)) (Rm,z::b (4+(2*j+3)) (o::a k Z),r).
Proof. eapply To_trans; [|eapply To_trans; [apply (backR j (b 3 (o::a k Z)))|]]; [go|]. rewrite (rep_add _ 4), rep_add. go. Qed.
Lemma sepH n Y r : To (Bm,z::o::b (1+n) (o::Y),o::o::r) (Bm,z::b n (o::Y),o::o::z::o::o::r).
Proof. destruct n; go. Qed.
Lemma carry (X W:list T) r n (H : forall r, To (Bm,X,o::o::r) (Rm,z::b n W,r)) : To (Bm,z::o::a 1 X,o::o::r) (Rm,z::b (3+n) W,r).
Proof. eapply To_trans; [|eapply To_trans; [apply H|]]; [go|]. rewrite rep_add. go. Qed.
Lemma sepD1 c k Z r : To (Bm,b (2*c+1) (o::a (1+k) Z),o::o::r) (Rm,z::b (2*c+4) (o::a k Z),r).
Proof.
  replace (2*c+4) with (4+2*c) by lia. destruct c; [eapply To_trans; [|apply (freshD 0)]; go|].
  replace (2*S c+1) with (2+(2*c+1)) by lia. rewrite rep_add.
  eapply To_trans; [|eapply To_trans; [apply (sepOdd c)|]]; [go|]. rewrite (Nat.add_comm c 1). apply (freshD (1+c)).
Qed.
Lemma sepD0 c k Z r : To (Bm,b (2*c+2) (o::a (2+k) Z),o::o::r) (Rm,z::b (2*c+7) (o::a k Z),r).
Proof.
  replace (2*c+7) with (4+(2*c+3)) by lia. rewrite Nat.add_comm, rep_add.
  eapply To_trans; [|eapply To_trans; [apply (sweepB c)|apply freshH]]. go.
Qed.
Lemma sepH1 c k Z r : To (Bm,z::o::b (2*c+1) (o::a (2+k) Z),o::o::r) (Rm,z::b (2*c+7) (o::a k Z),r).
Proof. replace (2*c+7) with (4+(2*c+3)) by lia. rewrite Nat.add_comm. via sepH. via sweepB. apply freshH. Qed.
Lemma sepH0 c k Z r : To (Bm,z::o::b (2*c+2) (o::a (1+k) Z),o::o::r) (Rm,z::b (2*c+6) (o::a k Z),r).
Proof.
  replace (2*c+6) with (4+2*(1+c)) by lia. replace (2*c+2) with (1+(2*c+1)) by lia. via sepH. via sepOdd.
  rewrite (Nat.add_comm c). apply freshD.
Qed.
Lemma sepC1 c k Z r : To (Bm,z::o::a 1 (b (2*c+1) (o::a (1+k) Z)),o::o::r) (Rm,z::b (2*c+7) (o::a k Z),r).
Proof. replace (2*c+7) with (3+(2*c+4)) by lia. apply carry; intros; apply sepD1. Qed.
Lemma sepC0 c k Z r : To (Bm,z::o::a 1 (b (2*c+2) (o::a (2+k) Z)),o::o::r) (Rm,z::b (2*c+10) (o::a k Z),r).
Proof. replace (2*c+10) with (3+(2*c+7)) by lia. apply carry; intros; apply sepD0. Qed.

(* a counter that is used up, and the first block *)
Lemma runOut N q W r : To (Rm,z::b N W,t::o::u (1+q) r) (Rm,z::t::b (2+N) W,o::u q r).
Proof. go. Qed.
Lemma writeA p : forall X s, To (Rm,z::t::X,o::u p s) (Rm,z::t::a p X,o::s).
Proof.
  induction p; intros; [apply To_refl|]. replace (S p) with (p+1) by lia. rewrite (rep_add _ p 1 X), Nat.add_comm.
  eapply To_trans; [|apply IHp]. go.
Qed.
Lemma back p q X r : To (Rm,z::t::X,o::u (1+p) (t::o::u (1+q) r)) (Rm,z::t::b 5 (o::a p X),o::u q r).
Proof.
  rewrite Nat.add_comm, rep_add. via writeA. go.
Qed.
Lemma backLast p X : To (Rm,z::t::X,o::u (1+p) []) (Rm,z::b 3 (o::a p X),[]).
Proof. rewrite Nat.add_comm, rep_add. via writeA. go. Qed.
Lemma headIn X : To (Rm,z::b 3 (o::X),[]) (Bm,X,o::o::u 2 []).
Proof. go. Qed.
Lemma headOne n X : To (Bm,a 1 X,o::o::u (1+n) []) (Bm,z::o::X,o::o::u (2+n) []).
Proof.
  eapply To_trans; [|eapply To_trans; [apply (backR (1+n) (o::X) [])|]]; [go|].
  eapply To_trans; [|apply sweepB]. replace (2*(2+n)) with (2+2*(1+n)) by lia. rewrite (rep_add _ 2). go.
Qed.
Lemma headTwo n X : To (Bm,z::o::a 2 X,o::o::u n []) (Bm,X,o::o::u (3+n) []).
Proof.
  eapply To_trans; [|eapply To_trans; [apply (backR n (b 3 (o::X)) [])|]]; [go|].
  replace (3+n) with ((2+n)+1) by lia. eapply To_trans; [|apply sepOdd].
  replace (2*(2+n)+1) with (2+(2*n+3)) by lia. rewrite (rep_add _ 2), (rep_add _ (2*n)). go.
Qed.
Lemma headCycs j : forall n k X, To (Bm,a (3*j+k) X,o::o::u (1+n) []) (Bm,a k X,o::o::u (1+n+4*j) []).
Proof.
  induction j; intros. { rewrite Nat.add_0_r. apply To_refl. }
  replace (3*S j+k) with (1+(2+(3*j+k))) by lia. rewrite (rep_add _ 1), (rep_add _ 2).
  via headOne. via headTwo. replace (1+n+4*S j) with (1+(4+n)+4*j) by lia. apply IHj.
Qed.
Lemma headOutEven n X : To (Rm,z::b (2*n) (o::X),[]) (Bm,z::o::X,o::o::u n []).
Proof. eapply To_step; [reflexivity|]. apply sweepB. Qed.
Lemma headOutOdd n X : To (Rm,z::b (2*n+1) (o::X),[]) (Bm,X,o::o::u (n+1) []).
Proof. eapply To_step; [reflexivity|]. apply sepOdd. Qed.

(* A block over its separator. The mode before it: D, or H with a carry. *)
Open Scope N_scope.
Inductive S := D | H (e:bool).
Definition out s (X:list T) := match s with D => X | H false => z::o::X | H true => z::o::a 1 X end.
(* n: separator, k: block, g: counter of the block before.
   inl: the next mode, the new counter, what is left of g; inr: g is too small, separator and block that remain. *)
Definition blk s n k g : (S*N*N) + (N*N) :=
  let half k G := let j := N.div2 k in fun M K => if j <=? g then inl (H (N.odd k),3*j+G,g-j) else inr (6*g+n+M,K-2*g-2) in
  let full G g x M := if k <=? g then inl (D,2*k+G,g-k) else inr (4*(g-x)+n+M,k-g-1) in
  let c := N.div2 n in
  if N.odd n then match s with D => full c g 0 5 | H false => half k c 8 k | H true => half (k+1) c 8 (k+1) end
  else match s with D => half k (c-1) 7 k | H false => full c g 0 6 | H true => full c (g+1) 1 10 end.
Notation "'#' n" := (N.to_nat n) (at level 5, format "'#' n").

Lemma out_e e X : out (H e) X = z::o::a (Nat.b2n e) X. Proof. destruct e; reflexivity. Qed.
Open Scope nat_scope.
(* from the first return on: the block takes all it needs from g, or uses g up *)
Section Inner.
Variables (Y X F:list T) (N k:nat).
Hypothesis (E:forall r, To (Bm,Y,o::o::r) (Rm,z::b N (o::a k X),r)).
Lemma runD g g' G : N mod 2 = 0 -> 2 <= N -> g = g'+(k+1) -> 2*G = N+4*k -> To (Bm,Y,o::o::u g F) (Bm,X,o::o::u G (t::o::u g' F)).
Proof.
  intros. via E. replace N with (2*((N/2-1)+1)) by lia. replace g with (1+g'+k) by lia.
  eapply To_trans; [apply (cycsD k _ _ 0)|]. replace G with (1+((N/2-1)+2*k)) by lia.
  replace (N/2-1+1+2*k) with (N/2-1+2*k+1) by lia. exact (inD (N/2-1+2*k) g' X F).
Qed.
Lemma runH g g' G e j : N mod 2 = 1 -> k = Nat.b2n e+2*j -> g = g'+(j+1) -> 2*G+1 = N+6*j -> To (Bm,Y,o::o::u g F) (Bm,out (H e) X,o::o::u G (t::o::u g' F)).
Proof.
  intros ? Hk **. via E. rewrite Hk. replace N with (2*(N/2)+1) at 1 by lia. replace g with (1+g'+j) by lia.
  eapply To_trans; [apply cycsH|]. replace G with (N/2+3*j) by lia. rewrite out_e. apply inH.
Qed.
Lemma useD g k' M : N mod 2 = 0 -> 2 <= N -> k = k'+g -> M = N+4*g -> To (Bm,Y,o::o::u g F) (V M 0 (a k' X) F).
Proof.
  intros ? ? Hk ->. via E. rewrite Hk. replace N with (2*((N/2-1)+1)) at 1 by lia.
  eapply To_trans; [apply (cycsD g _ 0)|]. replace (2*(N/2-1+1+2*g)) with (N+4*g) by lia. apply To_refl.
Qed.
Lemma useH g k' M : N mod 2 = 1 -> k = k'+2*g -> M = N+6*g -> To (Bm,Y,o::o::u g F) (V M 0 (a k' X) F).
Proof.
  intros ? Hk ->. via E. rewrite Hk. replace N with (2*(N/2)+1) at 1 by lia.
  eapply To_trans; [apply (cycsH g _ 0)|]. replace (2*(N/2+3*g)+1) with (N+6*g) by lia. apply To_refl.
Qed.
End Inner.

Lemma blk_ok s n k g X F : (1 <= n)%N -> (2 <= k)%N ->
  let c := (Bm,out s (b #n (o::a #k X)),o::o::u #g F) in
  match blk s n k g with
  | inl (s',G,g') => To c (Bm,out s' X,o::o::u #G (t::o::u #g' F))
  | inr (M,K) => (6 <= M)%N /\ To c (V (#M-2) 0 (a #K X) F)
  end.
Proof.
  intros Hn Hk c; subst c; unfold blk.
  pose proof (N.div2_odd n) as En. pose proof (N.div2_odd k) as Ek. pose proof (N.div2_odd (k+1)) as Ek1.
  destruct (N.odd n) eqn:On; cbn [N.b2n] in En; destruct s as [|[]]; cbn [out].
  all: match goal with |- context [if (?x <=? ?y)%N then _ else _] => destruct (N.leb_spec x y) end.
  all: try (split; [lia|]).
  all: set (cc := #(N.div2 n)).
  - replace #n with (2*cc+1) by lia. replace #k with (1+(#k-1)) by lia. eapply runD; [intro; apply sepD1|subst cc; lia..].
  - replace #n with (2*cc+1) by lia. replace #k with (1+(#k-1)) by lia. eapply useD; [intro; apply sepD1|subst cc; lia..].
  - replace #n with (2*cc+1) by lia. replace #k with (1+(#k-1)) by lia.
    eapply runH with (j := #(N.div2 (k+1))-1); [intro; apply sepC1|destruct (N.odd (k+1)); cbn [N.b2n Nat.b2n] in *; subst cc; lia..].
  - replace #n with (2*cc+1) by lia. replace #k with (1+(#k-1)) by lia. eapply useH; [intro; apply sepC1|subst cc; lia..].
  - replace #n with (2*cc+1) by lia. replace #k with (2+(#k-2)) by lia.
    eapply runH with (j := #(N.div2 k)-1); [intro; apply sepH1|destruct (N.odd k); cbn [N.b2n Nat.b2n] in *; subst cc; lia..].
  - replace #n with (2*cc+1) by lia. replace #k with (2+(#k-2)) by lia. eapply useH; [intro; apply sepH1|subst cc; lia..].
  - replace #n with (2*(cc-1)+2) by lia. replace #k with (2+(#k-2)) by lia.
    eapply runH with (j := #(N.div2 k)-1); [intro; apply sepD0|destruct (N.odd k); cbn [N.b2n Nat.b2n] in *; subst cc; lia..].
  - replace #n with (2*(cc-1)+2) by lia. replace #k with (2+(#k-2)) by lia. eapply useH; [intro; apply sepD0|subst cc; lia..].
  - replace #n with (2*(cc-1)+2) by lia. replace #k with (2+(#k-2)) by lia. eapply runD; [intro; apply sepC0|subst cc; lia..].
  - replace #n with (2*(cc-1)+2) by lia. replace #k with (2+(#k-2)) by lia. eapply useD; [intro; apply sepC0|subst cc; lia..].
  - replace #n with (2*(cc-1)+2) by lia. replace #k with (1+(#k-1)) by lia. eapply runD; [intro; apply sepH0|subst cc; lia..].
  - replace #n with (2*(cc-1)+2) by lia. replace #k with (1+(#k-1)) by lia. eapply useD; [intro; apply sepH0|subst cc; lia..].
Qed.

(* The same tapes with long runs as numbers, and one program on them. *)
Open Scope N_scope.
(* E: a part of the tape that is not looked at; rho says what is there *)
Inductive I := K (x:T) | A (n:N) | B (n:N) | U (n:N) | E (i:bool).
Section Rho.
Variable rho : bool -> list T.
Fixpoint de (l:list I) : list T := match l with
  | [] => [] | K x::l => x::de l | A n::l => a #n (de l) | B n::l => b #n (de l) | U n::l => u #n (de l) | E i::_ => rho i end.
Definition rA n l := if n =? 0 then l else match l with A m::l => A (n+m)::l | _ => A n::l end.
Definition rB n l := if n =? 0 then l else match l with B m::l => B (n+m)::l | _ => B n::l end.
Definition rU n l := if n =? 0 then l else match l with U m::l => U (n+m)::l | _ => U n::l end.
Definition outI s X := match s with D => X | H false => K z::K o::X | H true => K z::K o::A 1::X end.
Definition Ci := (Md * list I * list I)%type.
Definition dec (c:Ci) : Cf := let '(m,l,r) := c in (m,de l,de r).

Definition parse l := match l with
  | B n::K o::A k::X => Some (D,n,k,X)
  | K z::K o::B n::K o::A k::X => Some (H false,n,k,X)
  | K z::K o::A 1::B n::K o::A k::X => Some (H true,n,k,X)
  | _ => None end.
Definition block '(s,n,k,X) g Fs : option Ci :=
  if andb (1 <=? n) (2 <=? k) then
    match blk s n k g with
    | inl (s,G,g) => Some (Bm,outI s X,K o::K o::U G::K t::K o::rU g Fs)
    | inr (M,k) => match Fs with
      | [] => Some (Bm,if N.odd M then rA k X else K z::K o::rA k X,[K o;K o;U (if N.odd M then N.div2 M else N.div2 M-1)])
      | K t::K o::U q::r => if q =? 0 then None else Some (Rm,K z::K t::B M::K o::rA k X,K o::rU (q-1) r)
      | _ => None end
    end
  else None.
Definition first l m : option Ci := match l with
  | A k::X => if orb (k =? 0) (m =? 0) then None else
      let '(q,r) := N.div_eucl k 3 in
      Some (Bm,outI (match r with 0 => D | 1 => H false | _ => H true end) X,[K o;K o;U (4*q+m+(if r =? 0 then 0 else 1))])
  | K z::K o::A k::X => if k <=? 1 then None else Some (Bm,rA (k-2) X,[K o;K o;U (3+m)])
  | _ => None end.
Definition mac (c:Ci) : option Ci := match c with
  | (Bm,l,K o::K o::U g::Fs) => match parse l with
      | Some p => block p g Fs
      | None => match Fs with [] => first l g | _ => None end end
  | (Rm,K z::B 3::K o::X,[]) => Some (Bm,X,[K o;K o;U 2])
  | (Rm,K z::K t::X,K o::U p::Fs) => if p =? 0 then None else match Fs with
      | [] => Some (Rm,K z::B 3::K o::rA (p-1) X,[])
      | K t::K o::U q::r => if q =? 0 then None else Some (Rm,K z::K t::B 5::K o::rA (p-1) X,K o::rU (q-1) r)
      | _ => None end
  | _ => None end.

Local Opaque N.add N.sub N.mul N.div2.
Lemma repN w n m l : rep w #(n+m) l = rep w #n (rep w #m l).
Proof. rewrite N2Nat.inj_add. apply rep_add. Qed.
Lemma rA_ok n l : de (rA n l) = a #n (de l).
Proof. unfold rA. destruct (N.eqb_spec n 0); [subst; reflexivity|]. destruct l as [|[] ]; try reflexivity. cbn [de]. apply repN. Qed.
Lemma rB_ok n l : de (rB n l) = b #n (de l).
Proof. unfold rB. destruct (N.eqb_spec n 0); [subst; reflexivity|]. destruct l as [|[] ]; try reflexivity. cbn [de]. apply repN. Qed.
Lemma rU_ok n l : de (rU n l) = u #n (de l).
Proof. unfold rU. destruct (N.eqb_spec n 0); [subst; reflexivity|]. destruct l as [|[] ]; try reflexivity. cbn [de]. apply repN. Qed.
Lemma outI_ok s X : de (outI s X) = out s (de X). Proof. destruct s as [|[]]; reflexivity. Qed.
Lemma parse_ok l s n k X : parse l = Some (s,n,k,X) -> de l = out s (b #n (o::a #k (de X))).
Proof. unfold parse. intro H; brk H; injection H as <- <- <- <-; reflexivity. Qed.
Ltac ok := cbn [de dec]; rewrite ?rA_ok, ?rU_ok, ?outI_ok.
Lemma block_ok l s n k X g Fs c : parse l = Some (s,n,k,X) -> block (s,n,k,X) g Fs = Some c ->
  To (dec (Bm,l,K o::K o::U g::Fs)) (dec c).
Proof.
  intros P Eq. cbn [dec de]. rewrite (parse_ok _ _ _ _ _ P). unfold block in Eq.
  destruct (N.leb_spec 1 n), (N.leb_spec 2 k); try discriminate Eq; cbn [andb] in Eq.
  pose proof (blk_ok s n k g (de X) (de Fs) ltac:(assumption) ltac:(assumption)) as R; cbv zeta in R.
  destruct (blk s n k g) as [[[s' G] g']|[M k']].
  - injection Eq as <-. ok. exact R.
  - destruct R as [HM R]. pose proof (N.div2_odd M) as EM.
    destruct Fs as [|[[]| | | |] Fs]; try discriminate Eq.
    + injection Eq as <-. eapply To_trans; [exact R|]. unfold V. cbn [rep de].
      destruct (N.odd M); cbn [N.b2n] in EM; ok.
      * replace (#M-2)%nat with (2*(#(N.div2 M)-1)+1)%nat by lia. replace #(N.div2 M) with (#(N.div2 M)-1+1)%nat at 2 by lia. apply headOutOdd.
      * replace (#M-2)%nat with (2*#(N.div2 M-1))%nat by lia. apply headOutEven.
    + destruct Fs as [|[[]| | | |] [|[| | |q|] r]]; try discriminate Eq.
      destruct (N.eqb_spec q 0); [discriminate Eq|]. injection Eq as <-. eapply To_trans; [exact R|]. unfold V; cbn [rep]. ok.
      replace #q with (1+#(q-1))%nat by lia. eapply To_trans; [apply runOut|].
      replace (2+(#M-2))%nat with #M by lia. apply To_refl.
Qed.
Lemma first_ok l m c : first l m = Some c -> To (dec (Bm,l,[K o;K o;U m])) (dec c).
Proof.
  unfold first; intro Eq. destruct l as [|[[]|k| | |] X]; try discriminate Eq.
  - destruct X as [|[[]| | | |] [|[|k| | |] X]]; try discriminate Eq.
    destruct (N.leb_spec k 1); [discriminate Eq|]. injection Eq as <-. ok.
    replace #k with (2+#(k-2))%nat by lia. rewrite rep_add. replace #(3+m) with (3+#m)%nat by lia. apply headTwo.
  - destruct (N.eqb_spec k 0), (N.eqb_spec m 0); try discriminate Eq; cbn [orb] in Eq.
    pose proof (N.div_eucl_spec k 3) as Q. pose proof (N.mod_lt k 3 ltac:(lia)) as L. unfold N.modulo in L.
    destruct (N.div_eucl k 3) as [q r]; cbn [snd] in L. injection Eq as <-. ok.
    replace #k with (3*#q+#r)%nat by lia. replace #m with (1+(#m-1))%nat by lia. eapply To_trans; [apply headCycs|].
    assert (r = 0 \/ r = 1 \/ r = 2) as [ -> | [ -> | -> ] ] by lia; cbn [N.eqb Pos.eqb].
    + replace #(4*q+m+0) with (1+(#m-1)+4*#q)%nat by lia. apply To_refl.
    + replace #(4*q+m+1) with (2+((#m-1)+4*#q))%nat by lia. apply headOne.
    + replace #(4*q+m+1) with (2+((#m-1)+4*#q))%nat by lia. apply (headOne _ (o::z::t::de X)).
Qed.
Lemma mac_ok c c' : mac c = Some c' -> To (dec c) (dec c').
Proof.
  destruct c as [[[] l] r]; unfold mac; intro Eq; try discriminate Eq.
  - destruct l as [|[[]| | | |] l]; try discriminate Eq. destruct l as [|[[]| |n| |] X]; try discriminate Eq.
    + destruct r as [|[[]| | | |] [|[| | |p|] Fs]]; try discriminate Eq.
      destruct (N.eqb_spec p 0); [discriminate Eq|]. replace p with (1+(p-1)) at 1 by lia.
      destruct Fs as [|[[]| | | |] Fs]; try discriminate Eq.
      * injection Eq as <-. ok. rewrite repN. exact (backLast #(p-1) (de X)).
      * destruct Fs as [|[[]| | | |] [|[| | |q|] r]]; try discriminate Eq. destruct (N.eqb_spec q 0); [discriminate Eq|].
        injection Eq as <-. replace q with (1+(q-1)) at 1 by lia. ok. rewrite !repN. exact (back #(p-1) #(q-1) (de X) (de r)).
    + destruct n as [|[[]|[]|]]; try discriminate Eq. destruct X as [|[[]| | | |] X], r; try discriminate Eq.
      injection Eq as <-. apply (headIn (de X)).
  - destruct r as [|[[]| | | |] [|[[]| | | |] [|[| | |g|] Fs]]]; try discriminate Eq.
    destruct (parse l) as [[[[s n] k] X]|] eqn:P; [eapply block_ok; eassumption|].
    destruct Fs; [apply first_ok; exact Eq|discriminate Eq].
Qed.

(* Everything else: the token rules one at a time, on the first tokens of each side. *)
Fixpoint tk (n:nat) (l:list I) : list T * list I := match l with
  | [] => ([],[])
  | K x::l' => match n with 0%nat => ([],l) | Datatypes.S n => let '(p,q) := tk n l' in (x::p,q) end
  | E i::l => ([],E i::l)
  | A m::l => if m =? 0 then tk n l else ([o;z;t],rA (m-1) l)
  | B m::l => if m =? 0 then tk n l else if m =? 1 then let '(p,q) := tk (n-2) l in (o::z::p,q) else ([o;z;o;z],rB (m-2) l)
  | U m::l => if m =? 0 then tk n l else ([z;z;o;o],rU (m-1) l) end.
Fixpoint ks p l := match p with [] => l | x::p => K x::ks p l end.
Fixpoint reL l := match l with
  | K o::K z::K t::l => rA 1 (reL l) | K o::K z::l => rB 1 (reL l) | K x::l => K x::reL l | _ => l end.
Fixpoint reR l := match l with K z::K z::K o::K o::l => rU 1 (reR l) | K x::l => K x::reR l | _ => l end.
Definition seen (p:list T) (l:list I) := match l, p with [], _ | _, _::_::_::_ => true | _, _ => false end.
Inductive R := Go (c:Ci) | Halt | Stuck.
Definition raw (c:Ci) : R := let '(m,l,r) := c in
  let '(p,l) := tk 3 l in let '(q,r) := tk 3 r in
  if andb (seen p l) (seen q r) then match m, p with
    | Bm, t::_ => Halt
    | _, _ => match step (m,p,q) with Some (m,p,q) => Go (m,reL (ks p l),reR (ks q r)) | None => Stuck end end
  else Stuck.
(* the two sweeps, for the short blocks at the end of the list *)
Definition sweep (c:Ci) : option Ci := match c with
  | (Bm,K z::B n::X,K o::K o::r) => if n <=? 1 then None else Some (Bm,K z::if N.odd n then B 1::X else X,K o::K o::rU (N.div2 n) r)
  | (Rm,K z::X,K o::K z::K o::K o::U n::r) => if n =? 0 then None else Some (Rm,K z::rB (2*n) X,K o::K z::K o::K o::r)
  | _ => None end.
Definition next c := match mac c with Some c => Go c | None => match sweep c with Some c => Go c | None => raw c end end.
(* n steps, n in binary *)
Fixpoint run n c := match n with
  | xH => next c
  | xO n => match run n c with Go c => run n c | e => e end
  | xI n => match next c with Go c => match run n c with Go c => run n c | e => e end | e => e end end.

Lemma repS w n l : n <> 0 -> rep w #n l = w ++ rep w #(n-1) l.
Proof. intro. replace #n with (Datatypes.S #(n-1)) by lia. reflexivity. Qed.
Lemma tk_ok l : forall n, let '(p,q) := tk n l in de l = p ++ de q.
Proof.
  induction l as [|[x|m|m|m|m] l IH]; intros; cbn [tk]; [reflexivity|..].
  - destruct n; [reflexivity|]. specialize (IH n). destruct (tk n l). cbn. congruence.
  - destruct (N.eqb_spec m 0); [subst; apply IH|]. rewrite rA_ok. cbn [de]. rewrite repS by assumption. reflexivity.
  - destruct (N.eqb_spec m 0); [subst; apply IH|]. destruct (N.eqb_spec m 1).
    + subst. specialize (IH (n-2)%nat). destruct (tk (n-2) l). change (o::z::de l = o::z::l0 ++ de l1). congruence.
    + rewrite rB_ok. cbn [de]. rewrite repS, repS by lia. replace (m-1-1) with (m-2) by lia. reflexivity.
  - destruct (N.eqb_spec m 0); [subst; apply IH|]. rewrite rU_ok. cbn [de]. rewrite repS by assumption. reflexivity.
  - reflexivity.
Qed.
Lemma ks_ok p l : de (ks p l) = p ++ de l. Proof. induction p; cbn; congruence. Qed.
Lemma reL_ok l : de (reL l) = de l.
Proof.
  enough (IH:forall n l, (length l <= n)%nat -> de (reL l) = de l) by (eapply IH; apply le_n). clear l.
  induction n as [|n IH]; intros [|[x|m|m|m|m] l] Hn; try reflexivity; [cbn in Hn; lia|]. cbn [length] in Hn. destruct x; try (cbn; f_equal; apply IH; cbn [length] in *; lia).
  destruct l as [|[[]|m|m|m|m] l]; try reflexivity; try (cbn; do 2 f_equal; apply IH; cbn [length] in *; lia).
  destruct l as [|[[]|m|m|m|m] l]; try reflexivity.
  all: match goal with
    | |- de (reL (_::_::K t::?l)) = _ => change (de (rA 1 (reL l)) = o::z::t::de l); rewrite rA_ok, IH by (cbn [length] in *; lia); reflexivity
    | |- de (reL (K o::K o::?l)) = _ => change (o::de (reL (K o::l)) = o::de (K o::l)); rewrite IH by (cbn [length] in *; lia); reflexivity
    | |- de (reL (_::_::?l)) = _ => change (de (rB 1 (reL l)) = o::z::de l); rewrite rB_ok, IH by (cbn [length] in *; lia); reflexivity end.
Qed.
Lemma reR_ok l : de (reR l) = de l.
Proof.
  enough (IH:forall n l, (length l <= n)%nat -> de (reR l) = de l) by (eapply IH; apply le_n). clear l.
  induction n as [|n IH]; intros [|[x|m|m|m|m] l] Hn; try reflexivity; [cbn in Hn; lia|]. cbn [length] in Hn. destruct x; try (cbn; f_equal; apply IH; cbn [length] in *; lia).
  assert (E:forall l, reR (K z::l) = match l with K z::K o::K o::l => rU 1 (reR l) | _ => K z::reR l end) by (intros [|[[]| | | |] [|[[]| | | |] [|[[]| | | |] ]]]; reflexivity).
  rewrite E. destruct l as [|[[]| | | |] [|[[]| | | |] [|[[]| | | |] l]]]; try (cbn [de]; f_equal; apply IH; cbn [length] in *; lia).
  rewrite rU_ok, IH by (cbn [length] in *; lia). reflexivity.
Qed.
Lemma step_app m p q m' p' q' l r : step (m,p,q) = Some (m',p',q') ->
  (l = [] \/ 3 <= length p)%nat -> (r = [] \/ 3 <= length q)%nat -> step (m,p++l,q++r) = Some (m',p'++l,q'++r).
Proof.
  intros E Hl Hr. unfold step, up in E. destruct m; brk E; injection E as <- <- <-.
  all: destruct Hl as [->|Hl], Hr as [->|Hr]; try (cbn in Hl; lia); try (cbn in Hr; lia); rewrite ?app_nil_r; reflexivity.
Qed.

Lemma stop l r : halts tm (sem (Bm,t::l,r)).
Proof.
  eapply halts_evstep; [|do 1 (eapply evstep_step; [first [apply @step_left; reflexivity|apply @step_right; reflexivity]|cbn]); apply evstep_refl].
  exists 0%nat. eexists; split; [constructor|reflexivity].
Qed.
Lemma sweep_ok c c' : sweep c = Some c' -> To (dec c) (dec c').
Proof.
  destruct c as [[[] l] r]; unfold sweep; intro E; try discriminate E.
  all: destruct l as [|[[]| | | |] X]; try discriminate E.
  - destruct r as [|[[]| | | |] [|[[]| | | |] [|[[]| | | |] [|[[]| | | |] [|[| | |n|] r]]]]]; try discriminate E.
    destruct (N.eqb_spec n 0); [discriminate E|]. injection E as <-. cbn [dec de]. rewrite rB_ok, N2Nat.inj_mul. apply backR.
  - destruct X as [|[| |n| |] X]; try discriminate E. destruct r as [|[[]| | | |] [|[[]| | | |] r]]; try discriminate E.
    destruct (N.leb_spec n 1); [discriminate E|]. injection E as <-. pose proof (N.div2_odd n) as En. cbn [dec de]. rewrite rU_ok.
    replace #n with (2*#(N.div2 n)+#(N.b2n (N.odd n)))%nat by lia. rewrite rep_add. eapply To_trans; [apply sweepB|].
    destruct (N.odd n); apply To_refl.
Qed.
Lemma next_ok c : match next c with Go d => To (dec c) (dec d) | Halt => halts tm (sem (dec c)) | Stuck => True end.
Proof.
  unfold next. destruct (mac c) eqn:M; [apply mac_ok; exact M|]. destruct (sweep c) eqn:W; [apply sweep_ok; exact W|]. destruct c as [[m l] r]; unfold raw; cbn [dec].
  pose proof (tk_ok l 3) as L. destruct (tk 3 l) as [p l']. pose proof (tk_ok r 3) as Q. destruct (tk 3 r) as [q r']. rewrite L, Q.
  destruct (seen p l') eqn:Sl; [|exact Logic.I]. destruct (seen q r') eqn:Sr; [|exact Logic.I]. cbn [andb].
  assert (G : match (match step (m,p,q) with Some (m,p,q) => Go (m,reL (ks p l'),reR (ks q r')) | None => Stuck end) with
    Go d => To (m,p++de l',q++de r') (dec d) | _ => True end).
  { destruct (step (m,p,q)) as [[[m' p'] q']|] eqn:E; [|exact Logic.I]. cbn [dec]. rewrite reL_ok, reR_ok, !ks_ok.
    apply sound, step_app; [exact E|..]; [destruct l' as [|? ?]|destruct r' as [|? ?]]; auto; right.
    - destruct p as [|? [|? [|? ?]]]; try discriminate Sl; cbn; lia.
    - destruct q as [|? [|? [|? ?]]]; try discriminate Sr; cbn; lia. }
  destruct (step (m,p,q)) as [[[m' p'] q']|], m, p as [|[] p]; try exact G; apply stop.
Qed.
Lemma run_ok n : forall c, match run n c with Go d => To (dec c) (dec d) | Halt => halts tm (sem (dec c)) | Stuck => True end.
Proof.
  assert (J : forall f g, (forall c, match f c with Go d => To (dec c) (dec d) | Halt => halts tm (sem (dec c)) | Stuck => True end) ->
    (forall c, match g c with Go d => To (dec c) (dec d) | Halt => halts tm (sem (dec c)) | Stuck => True end) -> forall c,
    match (match f c with Go c => g c | e => e end) with Go d => To (dec c) (dec d) | Halt => halts tm (sem (dec c)) | Stuck => True end).
  { intros f1 g Hf Hg c. specialize (Hf c). destruct (f1 c) as [c'| |]; auto. specialize (Hg c'). destruct (g c') as [d| |]; auto.
    - eapply To_trans; eassumption.
    - eapply halts_evstep; eassumption. }
  induction n; cbn [run]; [|apply (J (run n) (run n)); assumption|apply next_ok].
  apply (J next (fun c => match run n c with Go c => run n c | e => e end)); [apply next_ok|apply J; assumption].
Qed.
Definition init : Ci := (Rm,[K z],[K o]).
End Rho.
Lemma start rho : c0 -[tm]->* sem (dec rho init).
Proof. do 12 (first [solve [apply evstep_refl'; cbn; rewrite <- ?const_unfold; reflexivity] | eapply evstep_step; [first [apply @step_left; reflexivity|apply @step_right; reflexivity]|cbn]]). Qed.
Theorem halts_of_run n : run n init = Halt -> halts tm c0.
Proof. intro E. pose proof (run_ok (fun _ => []) n init) as G. rewrite E in G. eapply halts_evstep; [exact G|apply start]. Qed.

(* a small run inside Coq: 2^19 steps, a little over 3,000 phases, without a halt *)
Example run_small : match run 524288 init with Go _ => true | _ => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Print Assumptions halts_of_run.
