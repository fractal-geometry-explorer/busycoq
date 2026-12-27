(* Two machines with the same table, started in different states, never halt from blank tape:
   1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA and 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB.
   Ported and shortened from the Lean proof by Javier De Jesus (original work under Apache License 2.0),
   https://github.com/javierdejesusda/bb6-block-words; its PROOF.md explains the argument. *)
From BusyCoq Require Import Individual62 ES_v3.
Require Import String List Bool PeanoNat Lia.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module BlockWords.
Notation hd := Streams.hd (only parsing).
Definition tm := Eval compute in (TM_from_str "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA").
Definition tm' := Eval compute in (TM_from_str "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB").

(* A word [p] is a left tape without the 1 under (or just left of) the head. *)
Notation i0 p := (S0 >> p) (only parsing).
Notation i1 p := (S1 >> p) (only parsing).
Notation blank := (const S0) (only parsing).
Notation nw p := (i0 (i1 p)) (only parsing).
Notation X0 p := (nw (nw p)) (only parsing).
Notation X1 p := (i1 (i1 (i1 (i1 p)))) (only parsing).
Notation P0 p := (i1 (i1 (i1 (i0 p)))) (only parsing).
Notation K0 p := (i1 (i0 (i1 (i0 p)))) (only parsing).
Notation x1 n p := ([S1;S1;S1;S1]^^n *> p) (only parsing).
Notation x0 n p := ([S0;S1;S0;S1]^^n *> p) (only parsing).
Notation cl n p := ([S1;S0]^^n *> p) (only parsing).
Notation Ac p R := (p {{A}}> i1 R) (only parsing).
Notation Bc p R := (i1 p {{B}}> R) (only parsing).
Notation Cc p R := (i1 p {{C}}> R) (only parsing).
(* The words (V, 4b+1, 1), (V, 4b+2, 1), (V, 4b+3, 1). *)
Notation Fb b V := (nw (x1 b (nw V))) (only parsing).
Notation Gb b V := (nw (i1 (x1 b (nw V)))) (only parsing).
Notation Hb b V := (nw (i1 (i1 (x1 b (nw V))))) (only parsing).

Lemma x1_1 n p : x1 n (i1 p) = i1 (x1 n p).
Proof. induction n; [reflexivity|]. cbn; f_equal; f_equal; f_equal; f_equal; exact IHn. Qed.
Lemma x1_S n p : x1 (S n) p = x1 n (X1 p).
Proof. symmetry; apply (lpow_shift' _ n [S1;S1;S1;S1]). Qed.
Lemma x0_S n p : x0 (S n) p = x0 n (X0 p).
Proof. symmetry; apply (lpow_shift' _ n [S0;S1;S0;S1]). Qed.

(** ** Runs with fuel *)
(* [G m c m' c']: for n <= m, if c' runs for n - (m - m') steps then c runs for n steps. *)
Definition Al n c := exists c', c -[tm]->> n / c'.
Definition G m c m' c' := m' <= m /\ forall n, n <= m -> Al (n - (m - m')) c' -> Al n c.

Lemma Al_mono n m c : Al n c -> m <= n -> Al m c.
Proof.
  intros [c' H] Hm. replace n with (m+(n-m)) in H by lia.
  apply rewind_split in H as [d [H _]]. exists d; exact H.
Qed.
Lemma Al_0 c : Al 0 c.
Proof. exists c; constructor. Qed.
Lemma Al_back k n c c' : c -[tm]->> k / c' -> Al (n-k) c' -> Al n c.
Proof.
  intros H [d H']. destruct (Nat.le_gt_cases n k).
  - eapply Al_mono; [exists c'; exact H|assumption].
  - exists d. replace n with (k+(n-k)) by lia. eapply multistep_trans; eauto.
Qed.
Lemma G_r m c : G m c m c.
Proof. split; [lia|]. intros n _ H; eapply Al_mono; [exact H|lia]. Qed.
Lemma G_t m c m1 c1 m2 c2 : G m c m1 c1 -> G m1 c1 m2 c2 -> G m c m2 c2.
Proof.
  intros [H1 H] [H2 H']; split; [lia|]. intros n Hn Ha.
  apply H; [exact Hn|]. apply H'; [lia|]. eapply Al_mono; [exact Ha|lia].
Qed.
Lemma G_e m c c1 m2 c2 : c -[tm]->* c1 -> G m c1 m2 c2 -> G m c m2 c2.
Proof.
  intros H; apply G_t; split; [lia|]. intros n _ Ha.
  apply evstep_multistep in H as [k H]. eapply Al_back; [exact H|]. eapply Al_mono; [exact Ha|lia].
Qed.
Lemma G_d m c c' : c -[tm]->+ c' -> G m c (m-1) c'.
Proof.
  intros H; split; [lia|]. intros n _ Ha.
  apply progress_multistep in H as [k H]. eapply Al_back; [exact H|]. eapply Al_mono; [exact Ha|lia].
Qed.
Lemma G_0 c c' : G 0 c 0 c'.
Proof. split; [lia|]. intros n Hn _. replace n with 0 by lia. apply Al_0. Qed.
Lemma G_low m c m' c' k : G m c m' c' -> k <= m -> G k c (k-(m-m')) c'.
Proof.
  intros [H1 H] Hk; split; [lia|]. intros n Hn Ha.
  apply H; [lia|]. eapply Al_mono; [exact Ha|lia].
Qed.
Lemma G_Al m c c' : G m c 0 c' -> Al m c.
Proof. intros [_ H]; apply H; [lia|]. rewrite Nat.sub_0_r, Nat.sub_diag. apply Al_0. Qed.

(** ** Machine rules *)
Lemma desc_f b V R : Ac (Fb (S b) V) R -[tm]->* Ac V (K0 (x1 b (P0 R))).
Proof. es. Qed.
Lemma desc_g b V R : Ac (Gb b V) R -[tm]->* Ac V (K0 (x1 b (i0 R))).
Proof. es. Qed.
Lemma desc_h b V R : Ac (Hb b V) R -[tm]->* Ac V (K0 (x1 b (i1 (i0 R)))).
Proof. es. Qed.
Lemma r_tick V R : Bc V (K0 R) -[tm]->* Bc (X0 V) R.
Proof. es. Qed.
Lemma r_step p R : Bc (nw p) (X1 R) -[tm]->* Ac (nw (X1 p)) R.
Proof. es. Qed.
Lemma r_pop p R : Bc (nw p) (P0 R) -[tm]->* Bc (nw (X1 p)) R.
Proof. es. Qed.
Lemma r_b0 p R : Bc p (i0 R) -[tm]->* Cc (i1 p) R.
Proof. es. Qed.
Lemma r_c1 p R : Cc (i1 (nw p)) (i1 R) -[tm]->* Bc (nw (i1 p)) (i1 R).
Proof. es. Qed.
Lemma r_c0 p R : Cc (i1 (nw p)) (i0 R) -[tm]->* Ac (X1 p) R.
Proof. es. Qed.
Lemma r_b10 p R : Bc p (i1 (i0 R)) -[tm]->* Bc (nw p) R.
Proof. es. Qed.
Lemma r_d0 V R : Ac (X0 V) R -[tm]->+ Bc (X1 V) R.
Proof. es. Qed.
Lemma r_d1 V R : Ac (X1 V) R -[tm]->* Ac V (K0 R).
Proof. es. Qed.
Lemma r_root p : Bc (nw p) (K0 blank) -[tm]->* Ac (nw (X1 p)) (K0 blank).
Proof. es. Qed.
Lemma r_s1 R : Ac (nw blank) (i1 R) -[tm]->+ Bc (i1 (i1 (i1 blank))) (i1 R).
Proof. es. Qed.
Lemma r_s2 R : Ac (i1 (i1 (i1 blank))) (i1 R) -[tm]->+ Bc (X0 blank) (i1 R).
Proof. es. Qed.

(* The overflow words (4k+1), (4k+3). *)
Definition bk (b:bool) k : side := if b then i1 (i1 (x1 k blank)) else x1 k blank.
(* The root words (1, 1) and (1). *)
Definition Rb (b:bool) : side := if b then nw blank else blank.

Lemma hit_one (b:bool) k i R :
  Ac (bk b k) (K0 (cl i (i1 (i1 (i1 R))))) -[tm]->+
  Bc (x0 (Nat.b2n b + S k) (Rb (negb b))) (K0 (cl i R)).
Proof.
  eapply progress_evstep_trans with (Bc blank ([S1;S0;S1;S0]^^k *> cl (3+Nat.b2n b) (K0 (cl i R)))).
  - destruct b; unfold bk; es.
  - generalize (K0 (cl i R)). destruct b; unfold Rb; es.
Qed.
Lemma hit_two (b:bool) k i R :
  Ac (Gb 0 (bk b k)) (K0 (cl i (i1 (i1 (i1 R))))) -[tm]->+
  Bc (X0 (bk (negb b) (Nat.b2n b + S k))) (K0 (cl i R)).
Proof. destruct b; unfold bk; es. Qed.

(** ** Frames over a base word whose hits are known *)
(* A tick of the word X, in front of a 1; a hit of the overflow word Z, in front of 1010 (10)^i 111. *)
Definition TK X m Y m' := m' <= m-1 /\ forall R, hd R = S1 -> G m (Ac X R) m' (Bc Y R).
Definition HT Z m W m' := m' <= m-1 /\
  forall i R, G m (Ac Z (K0 (cl i (i1 (i1 (i1 R)))))) m' (Bc W (K0 (cl i R))).

(* A context: groups 1111 (true, a step) and 1110 (false, a pop) in front of R. *)
Fixpoint ctx (gs:list bool) (R:side) : side :=
  match gs with
  | [] => R
  | true::gs => X1 (ctx gs R)
  | false::gs => P0 (ctx gs R)
  end.
Lemma ctx_app a b R : ctx (a++b) R = ctx a (ctx b R).
Proof. induction a as [|[] a IH]; cbn; [reflexivity|rewrite IH; reflexivity..]. Qed.
Lemma hd_ctx gs R : hd R = S1 -> hd (ctx gs R) = S1.
Proof. destruct gs as [|[] gs]; auto. Qed.
Lemma hd_x1 n R : hd R = S1 -> hd (x1 n R) = S1.
Proof. destruct n; auto. Qed.
Local Hint Resolve hd_ctx hd_x1 : core.
Local Hint Extern 1 (hd _ = S1) => reflexivity : core.

Ltac pows := cbn [Nat.pow Nat.add Nat.mul] in *; rewrite ?Nat.pow_succ_r', ?Nat.add_0_r in *;
  repeat match goal with
  | |- context [2^?x] => lazymatch goal with H : 0 < 2^x |- _ => fail | _ => idtac end;
      assert (0 < 2^x) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate)
  | _ : context [2^?x] |- _ => lazymatch goal with H : 0 < 2^x |- _ => fail | _ => idtac end;
      assert (0 < 2^x) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate)
  end.
Ltac pl := first [lia | pows; lia].
Lemma ple a b : a <= b -> 2^a <= 2^b.
Proof. apply Nat.pow_le_mono_r; discriminate. Qed.

Ltac go H := eapply G_t; [eapply H; eauto; try pl|].
Ltac nor H := intros ? ?; intros; apply H; pl.
Ltac ru r := eapply G_e; [apply r|].

Section Frames.
Variables (V:nat -> side) (mu:nat -> nat).
Definition OK t := TK (V t) (mu t) (V (S t)) (mu (S t)).
Definition HI t := HT (V t) (mu t) (V (S t)) (mu (S t)).
(* The base ticks normally at the ages T <= t < U; the same with one hit, at age h. *)
Definition Nor T U := forall t, T <= t < U -> OK t.
Definition One T U h := HI h /\ forall t, T <= t < U -> t <> h -> OK t.

Lemma enter T R : OK T -> G (mu T) (Ac (V T) (K0 R)) (mu (S T)) (Bc (X0 (V (S T))) R).
Proof. intros [_ H]. go H. ru r_tick. apply G_r. Qed.
Lemma enter_hit T R : HI T ->
  G (mu T) (Ac (V T) (K0 (i1 (i1 (i1 R))))) (mu (S T)) (Bc (X0 (V (S T))) R).
Proof. intros [_ H]. go (H 0). ru r_tick. apply G_r. Qed.
Lemma enter_f_hit T b R : HI T ->
  G (mu T) (Ac (Fb (S b) (V T)) R) (mu (S T)) (Bc (X0 (V (S T))) (x1 b (i0 R))).
Proof. intros H. ru desc_f. rewrite !x1_1. apply enter_hit, H. Qed.
Lemma enter_g_hit T b R : HI T ->
  G (mu T) (Ac (Gb (S b) (V T)) R) (mu (S T)) (Bc (X0 (V (S T))) (x1 b (i1 (i0 R)))).
Proof. intros H. ru desc_g. rewrite x1_S, !x1_1. rewrite <-(x1_1 b (i0 R)). apply enter_hit, H. Qed.

(* i steps without a hit. *)
Lemma runf i : forall T U R, S U = T + 2^i -> Nor T U ->
  G (mu T) (Bc (X0 (V T)) (x1 i R)) (mu U) (Bc (Fb i (V U)) R).
Proof.
  induction i; intros T U R HU H.
  - replace U with T by pl. apply G_r.
  - pose (M := T + 2^i - 1). assert (HM : S M = T + 2^i) by (subst M; pl). clearbody M. rewrite x1_S.
    go (IHi T M). { nor H. } ru r_step. ru desc_f. go (enter M). { apply H; pl. }
    go (IHi (S M) U). { nor H. }
    ru r_pop. apply G_r.
Qed.

Lemma frame_f b T U R : U = T + 2^b -> Nor T U ->
  G (mu T) (Ac (Fb (S b) (V T)) R) (mu U) (Bc (Fb (S b) (V U)) R).
Proof.
  intros HU H. ru desc_f. go enter. { apply H; pl. }
  go (runf b (S T) U). { nor H. } ru r_pop. apply G_r.
Qed.
Lemma frame_g b T U R : U = T + 2^b -> Nor T U ->
  G (mu T) (Ac (Gb b (V T)) R) (mu U) (Cc (i1 (Fb b (V U))) R).
Proof.
  intros HU H. ru desc_g. go enter. { apply H; pl. }
  go (runf b (S T) U). { nor H. } ru r_b0. apply G_r.
Qed.
Lemma frame_h b T U R : U = T + 2^b -> Nor T U ->
  G (mu T) (Ac (Hb b (V T)) R) (mu U) (Bc (nw (Fb b (V U))) R).
Proof.
  intros HU H. ru desc_h. go enter. { apply H; pl. }
  go (runf b (S T) U). { nor H. } ru r_b10. apply G_r.
Qed.
(* The first tick is a hit. *)
Lemma frame_f0 b T U R : U = T + 2^b -> One T U T ->
  G (mu T) (Ac (Fb (S b) (V T)) R) (mu U) (Cc (i1 (Fb b (V U))) R).
Proof.
  intros HU [H0 H]. go enter_f_hit. go (runf b (S T) U). { nor H. } ru r_b0. apply G_r.
Qed.
Lemma frame_g0 b T U R : U = T + 2^b -> One T U T ->
  G (mu T) (Ac (Gb (S b) (V T)) R) (mu U) (Bc (nw (Fb b (V U))) R).
Proof.
  intros HU [H0 H]. go enter_g_hit. go (runf b (S T) U). { nor H. } ru r_b10. apply G_r.
Qed.

(* S i steps with one hit, in front of a 1. *)
Lemma runf1 i : forall T U h R, S U = T + 2^S i -> T <= h < U -> One T U h ->
  G (mu T) (Bc (X0 (V T)) (x1 (S i) (i1 R))) (mu U) (Bc (Gb i (V U)) (i1 R)).
Proof.
  induction i; intros T U h R HU Hh [H0 H].
  - assert (h = T) by pl; subst h. ru r_step.
    go (frame_f0 0 T U). { split; [exact H0|nor H]. } ru r_c1. apply G_r.
  - pose (M := T + 2^S i - 1). assert (HM : S M = T + 2^S i) by (subst M; pl). clearbody M. rewrite x1_S.
    destruct (Nat.lt_trichotomy h M) as [Hm|[Hm|Hm]].
    + go (IHi T M h). { split; [exact H0|nor H]. } ru r_step.
      go (frame_g (S i) M U). { nor H. } ru r_c1. apply G_r.
    + subst h. go (runf (S i) T M). { nor H. } ru r_step.
      go (frame_f0 (S i) M U). { split; [exact H0|nor H]. } ru r_c1. apply G_r.
    + go (runf (S i) T M). { nor H. } ru r_step. ru desc_f. go enter. { apply H; pl. }
      go (IHi (S M) U h). { split; [exact H0|nor H]. } ru r_pop. apply G_r.
Qed.
Lemma frame_f1 b T U h R : U = T + 2^S b -> T < h < U -> One T U h ->
  G (mu T) (Ac (Fb (S (S b)) (V T)) R) (mu U) (Bc (Gb (S b) (V U)) R).
Proof.
  intros HU Hh [H0 H]. ru desc_f. go enter. { apply H; pl. }
  go (runf1 b (S T) U h). { split; [exact H0|nor H]. } ru r_pop. apply G_r.
Qed.

(* The rest of a g-frame after its first tick, with one hit: a call if it is in the first half, else late. *)
Lemma grun_call b T U h R : S U = T + 2^S b -> T <= h < T + 2^b -> One T U h ->
  G (mu T) (Bc (X0 (V T)) (x1 (S b) (i0 R))) (mu U) (Ac (x1 (S b) (nw (V U))) R).
Proof.
  intros HU Hh [H0 H]. pose (M := T + 2^b - 1). assert (HM : S M = T + 2^b) by (subst M; pl).
  clearbody M. rewrite x1_S. destruct (Nat.eq_dec h M) as [->|Hm].
  - go (runf b T M). { nor H. } ru r_step.
    go (frame_f0 b M U). { split; [exact H0|nor H]. } ru r_c0. apply G_r.
  - destruct b; [pl|]. go (runf1 b T M h). { split; [exact H0|nor H]. } ru r_step.
    go (frame_g (S b) M U). { nor H. } ru r_c0. apply G_r.
Qed.
Lemma grun_late b T U h R : S U = T + 2^S b -> T + 2^b <= h < U -> One T U h -> hd R = S1 ->
  G (mu T) (Bc (X0 (V T)) (x1 (S b) (i0 R))) (mu U) (Bc (Hb b (V U)) R).
Proof.
  intros HU Hh [H0 H] HR. pose (M := T + 2^b - 1). assert (HM : S M = T + 2^b) by (subst M; pl).
  clearbody M. rewrite x1_S. destruct b; [pl|].
  go (runf (S b) T M). { nor H. } ru r_step.
  go (frame_f1 b M U h). { split; [exact H0|nor H]. } ru r_b0.
  destruct R as [s R]; cbn in HR; subst s. ru r_c1. apply G_r.
Qed.
Lemma frame_g1_call b T U h R : U = T + 2^S b -> T < h <= T + 2^b -> One T U h ->
  G (mu T) (Ac (Gb (S b) (V T)) R) (mu U) (Ac (x1 (S b) (nw (V U))) R).
Proof.
  intros HU Hh [H0 H]. ru desc_g. go enter. { apply H; pl. }
  apply grun_call with h; try pl. split; [exact H0|nor H].
Qed.
Lemma frame_g1_late b T U h R : U = T + 2^S b -> T + 2^b < h < U -> One T U h -> hd R = S1 ->
  G (mu T) (Ac (Gb (S b) (V T)) R) (mu U) (Bc (Hb b (V U)) R).
Proof.
  intros HU Hh [H0 H] HR. ru desc_g. go enter. { apply H; pl. }
  apply grun_late with h; try pl; [split; [exact H0|nor H]|exact HR].
Qed.

(* A new base, made of the base of age I, with e digits, in front of the groups gs that are left of n:
   by a push, or by a call that is still to be made. *)
Definition Born m (k:side -> Q*tape) n lo hi := exists e gs I, e + 2 + length gs = n /\ lo < I <= hi /\
  ((forall R, hd R = S1 -> G m (k R) (mu I) (Bc (X0 (x1 e (nw (V I)))) (ctx gs R))) \/
   (forall R, hd R = S1 -> G m (k R) (mu I) (Ac (x1 (S e) (nw (V I))) (ctx gs R)))).
Lemma Born_pre m m' k k' x n n' lo hi hi' :
  (forall R, hd R = S1 -> G m (k R) m' (k' (ctx x R))) -> Born m' k' n lo hi ->
  hi <= hi' -> n' = n + length x -> Born m k n' lo hi'.
Proof.
  intros H (e&gs&I&H1&H2&H3) Hh ->. exists e, (gs++x), I. rewrite length_app. split; [lia|]. split; [lia|].
  destruct H3 as [H3|H3]; [left|right]; intros R HR; rewrite ctx_app;
    (eapply G_t; [apply H, HR|apply H3; auto]).
Qed.

Definition Two T U h1 h2 := HI h1 /\ HI h2 /\ forall t, T <= t < U -> t <> h1 -> t <> h2 -> OK t.

(* An f-frame that starts with a hit and has a second one: a call or late. *)
Lemma frame_f0h b T U h : U = T + 2^S b -> T < h < U -> Two T U T h ->
  (h <= T + 2^b /\ forall R,
    G (mu T) (Ac (Fb (S (S b)) (V T)) R) (mu U) (Ac (x1 (S b) (nw (V U))) R)) \/
  (T + 2^b < h /\ forall R, hd R = S1 ->
    G (mu T) (Ac (Fb (S (S b)) (V T)) R) (mu U) (Bc (Hb b (V U)) R)).
Proof.
  intros HU Hh (H0&H1&H). destruct (Nat.le_gt_cases h (T+2^b)); [left|right]; (split; [assumption|]); intros R.
  - go enter_f_hit. apply grun_call with h; try pl. split; [exact H1|nor H].
  - intros HR. go enter_f_hit. apply grun_late with h; try pl; [split; [exact H1|nor H]|exact HR].
Qed.

(* i steps with two hits. *)
Lemma runf2 i : forall T U h1 h2, S U = T + 2^i -> T <= h1 -> h1 < h2 < U -> Two T U h1 h2 ->
  (exists j, i = S (S j) /\ T + 2^S j <= h2 /\ forall R, hd R = S1 ->
    G (mu T) (Bc (X0 (V T)) (x1 i R)) (mu U) (Bc (Hb j (V U)) R)) \/
  Born (mu T) (fun R => Bc (X0 (V T)) (x1 i R)) i h2 U.
Proof.
  induction i; intros T U h1 h2 HU Ha Hb (H1&H2&H); [pl|].
  pose (M := T + 2^i - 1). assert (HM : S M = T + 2^i) by (subst M; pl). clearbody M.
  destruct (Nat.lt_ge_cases h2 M) as [C1|C1].
  { (* both hits in the first steps *)
    destruct (IHi T M h1 h2) as [(j&->&_&g)|g]; try pl; [split; [assumption|split; [assumption|nor H]]| |].
    - right. exists (S j), (@nil bool), (M + 2^S j). split; [cbn; lia|]. split; [pl|]. left. intros R HR.
      rewrite x1_S. go g. ru r_step. go (frame_h (S j) M). { nor H. } apply G_r.
    - right. eapply Born_pre with (x:=[true]); [|exact g|pl|cbn; lia]. intros R HR. rewrite x1_S. apply G_r. }
  destruct (Nat.lt_ge_cases h1 M) as [C2|C2].
  { (* the second hit in the last step *)
    destruct i; [pl|].
    assert (g : forall R, hd R = S1 ->
      G (mu T) (Bc (X0 (V T)) (x1 (S (S i)) R)) (mu M) (Ac (Gb (S i) (V M)) R)).
    { intros R HR. rewrite x1_S. go (runf1 i T M h1). { split; [exact H1|nor H]. } ru r_step. apply G_r. }
    destruct (Nat.eq_dec h2 M) as [->|C3].
    { right. exists i, (@nil bool), (M + 2^i). split; [cbn; lia|]. split; [pl|]. left. intros R HR.
      go g. go (frame_g0 i M). { split; [exact H2|nor H]. } apply G_r. }
    destruct (Nat.le_gt_cases h2 (M + 2^i)).
    - right. exists i, (@nil bool), U. split; [cbn; lia|]. split; [pl|]. right. intros R HR.
      go g. apply frame_g1_call with h2; try pl. split; [exact H2|nor H].
    - left. exists i. split; [reflexivity|]. split; [pl|]. intros R HR.
      go g. apply frame_g1_late with h2; try pl; [split; [exact H2|nor H]|exact HR]. }
  destruct i; [pl|].
  assert (g : forall R, hd R = S1 ->
    G (mu T) (Bc (X0 (V T)) (x1 (S (S i)) R)) (mu M) (Ac (Fb (S (S i)) (V M)) R)).
  { intros R HR. rewrite x1_S. go (runf (S i) T M). { nor H. } ru r_step. apply G_r. }
  destruct (Nat.eq_dec h1 M) as [->|C3].
  { (* the last step starts with the first hit *)
    destruct (frame_f0h i M U h2) as [[_ g']|[_ g']]; try pl; [split; [assumption|split; [assumption|nor H]]| |].
    - right. exists i, (@nil bool), U. split; [cbn; lia|]. split; [pl|]. right. intros R HR. go g. apply g'.
    - left. exists i. split; [reflexivity|]. split; [pl|]. intros R HR. go g. apply g', HR. }
  (* both hits inside the last step *)
  assert (g1 : forall R, hd R = S1 -> G (mu T) (Bc (X0 (V T)) (x1 (S (S i)) R)) (mu (S M))
    (Bc (X0 (V (S M))) (x1 (S i) (P0 R)))).
  { intros R HR. go g. ru desc_f. apply enter, H; pl. }
  destruct (IHi (S M) U h1 h2) as [(j&Ej&Hj&g')|g']; try pl; [split; [assumption|split; [assumption|nor H]]| |].
  - left. exists (S j). split; [lia|]. split; [injection Ej as ->; pl|]. intros R HR.
    go g1. go g'. ru r_pop. apply G_r.
  - right. eapply Born_pre with (x:=[false]); [|exact g'|pl|cbn; lia]. exact g1.
Qed.

(* An f-frame with two hits, both after its first tick. *)
Lemma frame_f2 b T U h1 h2 : U = T + 2^b -> T < h1 -> h1 < h2 < U -> Two T U h1 h2 ->
  (exists j, b = S j /\ T + 2^j <= h2 /\ forall R, hd R = S1 ->
    G (mu T) (Ac (Fb (S b) (V T)) R) (mu U) (Bc (Hb j (V U)) R)) \/
  Born (mu T) (fun R => Ac (Fb (S b) (V T)) R) (S b) h2 U.
Proof.
  intros HU Ha Hb (H1&H2&H).
  assert (g : forall R, G (mu T) (Ac (Fb (S b) (V T)) R) (mu (S T)) (Bc (X0 (V (S T))) (x1 b (P0 R)))).
  { intros R. ru desc_f. apply enter, H; pl. }
  destruct (runf2 b (S T) U h1 h2) as [(j&->&Hj&g')|g']; try pl; [split; [assumption|split; [assumption|nor H]]| |].
  - left. exists (S j). split; [reflexivity|]. split; [lia|]. intros R HR. go g. go g'. ru r_pop. apply G_r.
  - right. eapply Born_pre with (x:=[false]); [|exact g'|pl|cbn; lia]. intros R _. apply g.
Qed.
End Frames.

(** ** Digits, and the schedule of a base *)
Lemma TK_d0 X m : TK (X0 X) m (X1 X) (m-1).
Proof. split; [lia|]. intros R _. apply G_d, r_d0. Qed.
Lemma TK_d1 X m Y m' : TK X m Y m' -> TK (X1 X) m (X0 Y) m'.
Proof. intros [H0 H]; split; [exact H0|]. intros R _. ru r_d1. go H. ru r_tick. apply G_r. Qed.
Lemma TK_dn d X m Y m' : TK X m Y m' -> TK (x1 d X) m (x0 d Y) m'.
Proof. intros H. induction d; [exact H|]. apply TK_d1, IHd. Qed.
Lemma HT_d1 Z m W m' : HT Z m W m' -> HT (X1 Z) m (X0 W) m'.
Proof. intros [H0 H]; split; [exact H0|]. intros i R. ru r_d1. go (H (S (S i))). ru r_tick. apply G_r. Qed.
Lemma HT_dn d Z m W m' : HT Z m W m' -> HT (x1 d Z) m (x0 d W) m'.
Proof. intros H. induction d; [exact H|]. apply HT_d1, IHd. Qed.
Lemma TK_low X m Y m' k : TK X m Y m' -> k <= m -> TK X k Y (k-(m-m')).
Proof. intros [H0 H] Hk; split; [lia|]. intros R HR. eapply G_low; [apply H, HR|exact Hk]. Qed.
Lemma TK_0 X Y : TK X 0 Y 0.
Proof. split; [lia|]. intros; apply G_0. Qed.

(* A path of ordinary ticks, with any fuel; one more digit makes two ticks of one. *)
Definition Fr (P:nat -> side) n := forall t, t < n -> forall m, TK (P t) m (P (S t)) (m-1).
Definition D1 (P:nat -> side) j : side :=
  if Nat.even j then X0 (P (Nat.div2 j)) else X1 (P (Nat.div2 j)).
Fixpoint Dn k P := match k with O => P | S k => D1 (Dn k P) end.
(* U with the k binary digits of v behind it. *)
Definition dig k U v := Dn k (fun _ => U) v.

Lemma D1_even P j : D1 P (2*j) = X0 (P j).
Proof. unfold D1. rewrite Nat.even_mul, Nat.div2_double. reflexivity. Qed.
Lemma D1_odd P j : D1 P (S (2*j)) = X1 (P j).
Proof. unfold D1. rewrite Nat.even_succ, Nat.odd_mul, Nat.div2_succ_double. reflexivity. Qed.
Lemma Fr_d1 P n : Fr P n -> Fr (D1 P) (S (2*n)).
Proof.
  intros H t Ht m. destruct (Nat.Even_or_Odd t) as [[j ->]|[j ->]].
  - rewrite D1_even, D1_odd. apply TK_d0.
  - rewrite Nat.add_1_r, D1_odd, <-(Nat.mul_succ_r 2 j) || replace (S (2*j+1)) with (2*S j) by lia.
    rewrite ?Nat.add_1_r, ?D1_odd, D1_even. apply TK_d1, H; lia.
Qed.
Lemma pow_pos k n : 0 < 2^k * S n.
Proof. pows. nia. Qed.
Lemma Fr_dn P n k : Fr P n -> Fr (Dn k P) (2^k * S n - 1).
Proof.
  intros H. induction k; [cbn; rewrite Nat.add_0_r, Nat.sub_0_r; exact H|].
  apply Fr_d1 in IHk. pose proof (pow_pos k n).
  replace (2^S k * S n - 1) with (S (2*(2^k * S n - 1))) by (rewrite Nat.pow_succ_r', <-Nat.mul_assoc; lia).
  exact IHk.
Qed.
Lemma Dn_lo P k j : Dn k P (2^k*j) = x0 k (P j).
Proof.
  induction k; [cbn; f_equal; lia|].
  rewrite Nat.pow_succ_r', <-Nat.mul_assoc. cbn [Dn]. rewrite D1_even, IHk. reflexivity.
Qed.
Lemma Dn_hi P k j : Dn k P (2^k * S j - 1) = x1 k (P j).
Proof.
  induction k; [cbn; f_equal; lia|]. pose proof (pow_pos k j).
  replace (2^S k * S j - 1) with (S (2*(2^k * S j - 1))) by (rewrite Nat.pow_succ_r', <-Nat.mul_assoc; lia).
  cbn [Dn]. rewrite D1_odd, IHk. reflexivity.
Qed.
Lemma dig_0 k U : dig k U 0 = x0 k U.
Proof. unfold dig. pose proof (Dn_lo (fun _ => U) k 0) as H. rewrite Nat.mul_0_r in H. exact H. Qed.
Lemma dig_max k U : dig k U (2^k-1) = x1 k U.
Proof. unfold dig. pose proof (Dn_hi (fun _ => U) k 0) as H. rewrite Nat.mul_1_r in H. exact H. Qed.
Lemma Fr_dig k U : Fr (dig k U) (2^k-1).
Proof.
  replace (2^k-1) with (2^k*1-1) by lia. apply (Fr_dn (fun _ => U) 0). intros t Ht; lia.
Qed.

(* The forms of an overflow word: (4a+1), and (4k+1 or 4k+3, 2, 4d+1). *)
Inductive Fm := one (a:nat) | two (b:bool) (k d:nat).
Definition word f : side :=
  match f with one a => x1 a blank | two b k d => x1 d (Gb 0 (bk b k)) end.
(* Its weight, the ticks from this hit to the next one, and the root of the base after that. *)
Definition wt f := match f with one a => S a | two _ k d => S (S (k+d)) end.
Definition gap f := match f with one a => 2^S (S (S a)) | two _ _ d => 2^S d end.
Definition rt f := match f with one _ => true | two b _ _ => b end.
(* The bounds for a hit at tick x. *)
Definition Bd f l x :=
  match f with
  | one a => l + 1 <= a /\ x + 2^l <= 4*2^a /\ 2^a + 2 <= 2*x
  | two _ k d => l <= k+d /\ x + 2^l <= 4*2^(k+d) /\ 2 <= k
  end.

Lemma HT_block b k m : HT (bk b k) m (x0 (Nat.b2n b + S k) (Rb (negb b))) (m-1).
Proof. split; [lia|]. intros i R. apply G_d, hit_one. Qed.
Lemma HT_pair b k d m :
  HT (x1 d (Gb 0 (bk b k))) m (x0 (S d) (bk (negb b) (Nat.b2n b + S k))) (m-1).
Proof. rewrite x0_S. apply HT_dn. split; [lia|]. intros i R. apply G_d, hit_two. Qed.

(* (1, 1), (4), (1, 1, 1), (5). *)
Definition P4 t : side :=
  match t with 0 => nw blank | 1 => i1 (i1 (i1 blank)) | 2 => X0 blank | _ => X1 blank end.
Lemma P4_fr : Fr P4 3.
Proof.
  intros t Ht m. destruct t as [|[|[|]]]; [| |apply TK_d0|lia]; (split; [lia|]); intros [s R] HR;
    cbn in HR; subst s; apply G_d; [apply r_s1|apply r_s2].
Qed.

(* n ticks from X to Y, with fuel m at the start. *)
Fixpoint Pa n m (X Y:side) := match n with
  | O => X = Y
  | S n => exists X' m', TK X m X' m' /\ Pa n m' X' Y
  end.
Lemma Pa_low n : forall m k X Y, Pa n m X Y -> k <= m -> Pa n k X Y.
Proof.
  induction n; [auto|]. intros m k X Y (X'&m'&H&H') Hk. exists X', (k-(m-m')).
  split; [apply TK_low; assumption|]. eapply IHn; [exact H'|lia].
Qed.
Lemma Pa_x1 n : forall m X Y, Pa n m X Y -> Pa (2*n) m (X1 X) (X1 Y).
Proof.
  induction n; intros m X Y H; [cbn in H; subst; reflexivity|]. destruct H as (X'&m'&H&H').
  replace (2*S n) with (S (S (2*n))) by lia.
  exists (X0 X'), m'. split; [apply TK_d1, H|]. exists (X1 X'), (m'-1). split; [apply TK_d0|].
  apply IHn. eapply Pa_low; [exact H'|lia].
Qed.
Lemma Pa_x0 n m X Y : Pa n m X Y -> Pa (S (2*n)) m (X0 X) (X1 Y).
Proof. intros H. exists (X1 X), (m-1). split; [apply TK_d0|]. apply Pa_x1. eapply Pa_low; [exact H|lia]. Qed.
Lemma Pa_0 n X Y : Pa (S n) 0 X Y.
Proof. revert X; induction n; intros X; exists Y, 0; (split; [apply TK_0|]); [reflexivity|apply IHn]. Qed.
Lemma Pa_path n : forall m X Y, Pa n m X Y ->
  exists V mu, V 0 = X /\ mu 0 = m /\ V n = Y /\ forall t, t < n -> OK V mu t.
Proof.
  induction n; intros m X Y H.
  - exists (fun _:nat => X), (fun _:nat => m). repeat split; [exact H|lia..].
  - destruct H as (X'&m'&H&H'). destruct (IHn _ _ _ H') as (V&mu&<-&<-&H3&H4).
    exists (fun t => match t with 0 => X | S t => V t end), (fun t:nat => match t with 0 => m | S t => mu t end).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact H3|].
    intros [|t] Ht; [exact H|apply H4; lia].
Qed.

(** ** The first hit of a word is known *)
(* X first hits at a form f, within the bounds; s ticks have gone already. In [Sp1], X itself is not the hit. *)
Definition Sp l s m X := exists f n, Pa n m X (word f) /\ Bd f l (n+1+s).
Definition Sp1 l s m X := exists X' m', TK X m X' m' /\ Sp l (S s) m' X'.
Lemma Sp1_Sp l s m X : Sp1 l s m X -> Sp l s m X.
Proof.
  intros (X'&m'&H&f&n&H1&H2). exists f, (S n). split; [exists X', m'; auto|].
  replace (S n+1+s) with (n+1+S s) by lia. exact H2.
Qed.

Definition up f := match f with one a => one (S a) | two b k d => two b k (S d) end.
Lemma up_word f : word (up f) = X1 (word f).
Proof. destruct f; reflexivity. Qed.
Lemma Bd_up f l x l' y : Bd f l x -> l' <= S l -> y + 2^l' <= 2*(x + 2^l) -> 2*x <= y+1 -> Bd (up f) l' y.
Proof. destruct f; cbn [Bd up]; rewrite ?Nat.add_succ_r; pl. Qed.
Lemma Sp_x1 l m X : Sp l 0 m X -> Sp (S l) 0 m (X1 X).
Proof.
  intros (f&n&H1&H2). exists (up f), (2*n). rewrite up_word. split; [apply Pa_x1, H1|].
  eapply Bd_up; [exact H2|pl..].
Qed.
Lemma Sp_x0 l s m X : Sp l s m X -> s <= 1 -> Sp (S l) s m (X0 X).
Proof.
  intros (f&n&H1&H2) Hs. exists (up f), (S (2*n)). rewrite up_word. split; [apply Pa_x0, H1|].
  eapply Bd_up; [exact H2|pl..].
Qed.
Lemma Sp1_x0 l m X : Sp1 l 0 m X -> Sp1 (S l) 0 m (X0 X).
Proof.
  intros H. apply Sp1_Sp in H as (f&n&H1&H2). exists (X1 X), (m-1). split; [apply TK_d0|].
  exists (up f), (2*n). rewrite up_word. split; [apply Pa_x1; eapply Pa_low; [exact H1|lia]|].
  eapply Bd_up; [exact H2|pl..].
Qed.
Lemma Sp_x1n l m X e : Sp l 0 m X -> Sp (e+l) 0 m (x1 e X).
Proof. intros H. induction e; [exact H|]. apply Sp_x1, IHe. Qed.
Lemma Sp_x0n l s m X e : Sp l s m X -> s <= 1 -> Sp (e+l) s m (x0 e X).
Proof. intros H Hs. induction e; [exact H|]. apply Sp_x0; assumption. Qed.
(* The digit word X0 X with any number q of ticks that have gone. *)
Lemma Sp_x0_free l s m k q X : Sp l s m X -> s <= 1 -> k < l -> 1 <= q <= 2^l -> Sp k q m (X0 X).
Proof.
  intros (f&n&H1&H2) Hs Hk Hq. exists (up f), (S (2*n)). rewrite up_word. split; [apply Pa_x0, H1|].
  pose proof (ple (S k) l Hk). eapply Bd_up; [exact H2|pl..].
Qed.
Lemma Sp_0 l s X : Sp l s 0 X.
Proof.
  pose proof (Nat.pow_gt_lin_r 2 (l+s) ltac:(lia)). pose proof (ple l (l+s) ltac:(lia)).
  exists (one (S (l+s))), (S (2*2^(l+s))). split; [apply Pa_0|]. cbn [Bd]. pl.
Qed.

(** ** The base over its first two hits *)
(* A base with hits at the ages t1 < t2; after the second hit it is a counter with K + 2 digits. *)
Record Bas V mu t1 t2 K r : Prop := {
  b_lt : t1 < t2;
  b_h1 : HI V mu t1;
  b_h2 : HI V mu t2;
  b_ok : forall t, t < t2 + 2^S (S K) -> t <> t1 -> t <> t2 -> OK V mu t;
  b_dg : forall v, V (S t2 + v) = dig (S (S K)) (Rb r) v;
  b_w2 : exists b k, V t2 = bk b k /\ K <= k /\ 2 <= k /\ S t2 + 2*2^K <= 4*2^k;
  b_up : S t2 <= 6*2^K;
  b_1 : 1 <= K }.

Lemma Bas_mu V mu t1 t2 K r T U : Bas V mu t1 t2 K r -> T < U <= t2 + 2^S (S K) -> mu U <= mu T - 1.
Proof.
  intros B. induction U; [lia|]. intros H.
  assert (mu (S U) <= mu U - 1).
  { destruct (Nat.eq_dec U t1) as [->|]; [apply (b_h1 _ _ _ _ _ _ B)|].
    destruct (Nat.eq_dec U t2) as [->|]; [apply (b_h2 _ _ _ _ _ _ B)|].
    apply (b_ok _ _ _ _ _ _ B); lia. }
  destruct (Nat.eq_dec T U) as [->|]; [assumption|]. lia.
Qed.

Lemma glue V0 mu0 P1 P2 n g N : (forall t, t < n -> OK V0 mu0 t) ->
  (forall m, HT (V0 n) m (P1 0) (m-1)) -> Fr P1 g -> (forall m, HT (P1 g) m (P2 0) (m-1)) -> Fr P2 N ->
  exists V mu, V 0 = V0 0 /\ mu 0 = mu0 0 /\ HI V mu n /\ HI V mu (n + S g) /\
    (forall t, t < n + S g + S N -> t <> n -> t <> n + S g -> OK V mu t) /\ V (n + S g) = P1 g /\
    forall v, V (S (n + S g) + v) = P2 v.
Proof.
  intros H0 a1 f1 a2 f2.
  pose (V := fun t => if t <=? n then V0 t else if t <=? n + S g then P1 (t-n-1) else P2 (t-n-g-2)).
  pose (mu := fun t => if t <=? n then mu0 t else mu0 n - (t-n)).
  assert (v0 : forall t, t <= n -> V t = V0 t).
  { intros t Ht; unfold V. destruct (Nat.leb_spec t n); [reflexivity|lia]. }
  assert (v1 : forall j, j <= g -> V (S n + j) = P1 j).
  { intros j Hj; unfold V. destruct (Nat.leb_spec (S n+j) n); [lia|].
    destruct (Nat.leb_spec (S n+j) (n + S g)); [f_equal; lia|lia]. }
  assert (v2 : forall j, V (S (n + S g) + j) = P2 j).
  { intros j; unfold V. destruct (Nat.leb_spec (S (n+S g)+j) n); [lia|].
    destruct (Nat.leb_spec (S (n+S g)+j) (n + S g)); [lia|f_equal; lia]. }
  assert (m0 : forall t, t <= n -> mu t = mu0 t).
  { intros t Ht; unfold mu. destruct (Nat.leb_spec t n); [reflexivity|lia]. }
  assert (m1 : forall t, n <= t -> mu (S t) = mu t - 1).
  { intros t Ht; unfold mu. destruct (Nat.leb_spec (S t) n), (Nat.leb_spec t n); try lia.
    replace t with n by lia. lia. }
  assert (e0 : V (S n) = P1 0) by (rewrite <-(v1 0 ltac:(lia)); f_equal; lia).
  assert (e1 : V (n + S g) = P1 g) by (rewrite <-(v1 g ltac:(lia)); f_equal; lia).
  assert (e2 : V (S (n + S g)) = P2 0) by (rewrite <-(v2 0); f_equal; lia).
  clearbody V mu. exists V, mu. split; [apply v0; lia|]. split; [apply m0; lia|].
  split; [unfold HI; rewrite m1, e0, v0 by lia; apply a1|].
  split; [unfold HI; rewrite m1, e1, e2 by lia; apply a2|].
  split; [|split; [exact e1|exact v2]].
  intros t H1 H2 H3; unfold OK. destruct (Nat.lt_ge_cases t n) as [C|C].
  { rewrite !v0, !m0 by lia. apply H0, C. }
  rewrite m1 by lia. destruct (Nat.lt_ge_cases t (n + S g)) as [C'|C'].
  - assert (Hj : exists j, t = S n + j) by (exists (t - S n); lia); destruct Hj as [j ->].
    replace (S (S n + j)) with (S n + S j) by lia. rewrite !v1 by lia. apply f1; lia.
  - assert (Hj : exists j, t = S (n + S g) + j) by (exists (t - S (n + S g)); lia); destruct Hj as [j ->].
    replace (S (S (n + S g) + j)) with (S (n + S g) + S j) by lia. rewrite !v2. apply f2; lia.
Qed.

Lemma bk_x1 b j k : x1 j (bk b k) = bk b (j+k).
Proof. destruct b; unfold bk; rewrite ?x1_1, lpow_add'; reflexivity. Qed.

Lemma sched f n m X : Pa n m X (word f) ->
  match f with one a => S n <= 4*2^a | two _ k d => S n <= 4*2^(k+d) /\ 2 <= k end ->
  exists V mu, V 0 = X /\ mu 0 = m /\ Bas V mu n (n + gap f) (wt f) (rt f).
Proof.
  intros H u. apply Pa_path in H as (V0&mu0&<-&<-&H3&H4).
  destruct f as [a|b k d]; cbn [word gap wt rt] in *.
  - assert (E : S (2^S a * 4 - 1) = 2^S (S (S a))) by pl.
    destruct (glue V0 mu0 (Dn (S a) P4) (dig (S (S (S a))) (Rb true)) n (2^S a * 4 - 1) (2^S (S (S a)) - 1))
      as (V&mu&b1&b2&b3&b4&b5&b6&b7); [exact H4| | | |apply Fr_dig|].
    + intros m. rewrite H3. pose proof (Dn_lo P4 (S a) 0) as e. rewrite Nat.mul_0_r in e. rewrite e.
      apply (HT_block false a).
    + apply Fr_dn, P4_fr.
    + intros m. rewrite (Dn_hi P4 (S a) 3), dig_0. unfold P4. rewrite <-x1_S. apply (HT_block false (S (S a))).
    + rewrite E in *. exists V, mu. split; [exact b1|]. split; [exact b2|]. split; try assumption; try pl.
      * intros t Ht. apply b5. pl.
      * exists false, (S (S a)). rewrite b6, <-E, (Dn_hi P4 (S a) 3). split; [symmetry; apply x1_S|]. pl.
  - assert (E : S (2^S d - 1) = 2^S d) by pl.
    pose proof (ple (S (S d)) (k+d) ltac:(lia)) as q.
    assert (e : dig (S d) (bk (negb b) (Nat.b2n b + S k)) (2^S d - 1) = bk (negb b) (Nat.b2n b + S (S (k+d)))).
    { rewrite dig_max, bk_x1. f_equal. lia. }
    destruct (glue V0 mu0 (dig (S d) (bk (negb b) (Nat.b2n b + S k))) (dig (S (S (S (S (k+d))))) (Rb b))
      n (2^S d - 1) (2^S (S (S (S (k+d)))) - 1)) as (V&mu&b1&b2&b3&b4&b5&b6&b7);
      [exact H4| |apply Fr_dig| |apply Fr_dig|].
    + intros m. rewrite H3, dig_0. apply HT_pair.
    + intros m. rewrite e, dig_0. pose proof (HT_block (negb b) (Nat.b2n b + S (S (k+d))) m) as h.
      destruct b; exact h.
    + rewrite E in *. exists V, mu. split; [exact b1|]. split; [exact b2|]. split; try assumption; try pl.
      * intros t Ht. apply b5. pl.
      * exists (negb b), (Nat.b2n b + S (S (k+d))). rewrite b6, e. split; [reflexivity|]. destruct b; cbn [Nat.b2n]; pl.
Qed.

(* The g-frame of length 2^(K+2) in which a one-block base has its second hit: a call. *)
Definition Call t1 t2 K (r:bool) T i := i = S (S K) /\ r = true /\ t1 < T < t2 /\ t2 <= T + 2^S K /\
  16*(T + 2^S (S K)) <= 16*t2 + 15*2^S (S K).
(* The place of the second hit among the steps of a run. *)
Definition Rad t1 t2 K r l s := forall T i, T + s <= 2^i -> 2^i <= T + 2^l -> T <= t2 ->
  i <= K \/ (i = S K /\ T + 2^i <= t2) \/ Call t1 t2 K r T i.

Lemma Sp_bas l s m X : Sp l s m X -> s <= 1 ->
  exists V mu t1 t2 K r, V 0 = X /\ mu 0 = m /\ Bas V mu t1 t2 K r /\ S (S l) <= K /\ Rad t1 t2 K r l s.
Proof.
  intros (f&n&H1&H2) Hs.
  destruct (sched f n m X H1) as (V&mu&b1&b2&B); [destruct f; cbn [Bd] in H2; lia|].
  exists V, mu, n, (n + gap f), (wt f), (rt f). split; [exact b1|]. split; [exact b2|]. split; [exact B|]. clear B.
  destruct f as [a|b k d]; cbn [Bd gap wt rt] in *; (split; [lia|]); intros T i c1 c2 c3; unfold Call.
  - pose proof (ple (S l) a ltac:(lia)) as q.
    destruct (Nat.le_gt_cases i (S a)) as [|e1]; [left; assumption|right].
    destruct (Nat.eq_dec i (S (S a))) as [->|e2]; [left; pl|right].
    destruct (Nat.eq_dec i (S (S (S a)))) as [->|e3]; [repeat split; pl|].
    pose proof (ple (S (S (S (S a)))) i ltac:(lia)). pl.
  - left. destruct (Nat.le_gt_cases i (S (S (k+d)))) as [|e1]; [assumption|].
    pose proof (ple (S (S (S (k+d)))) i ltac:(lia)). pose proof (ple (S (S d)) (k+d) ltac:(lia)). pl.
Qed.

(** ** One frame *)
Lemma c1 m p R : hd R = S1 -> G m (Cc (i1 (nw p)) R) m (Bc (nw (i1 p)) R).
Proof. destruct R as [s R]; cbn; intros ->. ru r_c1. apply G_r. Qed.

Section Frame.
Variables (V:nat -> side) (t1 t2 K:nat).
(* The frame word w over the base of age T has index i; its mode is the number of hits so far. *)
Inductive Sta : nat -> nat -> side -> Prop :=
| Sf i T : T <= t1 -> Sta i T (Fb i (V T))
| Sg b T : t1 < T <= t2 -> Sta (S b) T (Gb b (V T))
| Sh b T : t2 < T <= t2 + 2^b -> Sta (S (S b)) T (Hb b (V T)).
(* The frame word w is entered at age T; without a hit it takes 2^i ticks
   (mode h: 2^(i-1), and a new base is pushed). *)
Inductive Frm : nat -> nat -> side -> Prop :=
| Ff i T : T <= t1 -> Frm i T (Fb (S i) (V T))
| Fg i T : t1 < T <= t2 -> Frm i T (Gb i (V T))
| Fh b T : t2 < T -> T + 2^b <= t2 + 2^S K -> Frm (S b) T (Hb b (V T)).

Lemma Sta_frm i T w : Sta (S i) T w -> (t2 < T -> i <= S K) -> Frm i T w.
Proof.
  intros H Hi. inversion H; subst; constructor; try lia. pose proof (ple (S b) (S K) ltac:(lia)). pl.
Qed.
(* The word of the next frame, after a step; the same word after a pop. *)
Lemma Sta_grow i T w : Sta i T w -> (t2 < T -> i <= S K) -> exists p, w = nw p /\ Frm i T (nw (X1 p)).
Proof.
  intros H Hi. inversion H; subst; eexists; (split; [reflexivity|]).
  - apply (Ff i T). assumption.
  - apply (Fg (S b) T). assumption.
  - apply (Fh (S b) T); [lia|]. pose proof (ple (S b) K ltac:(lia)). pl.
Qed.
Lemma Sta_pop i T p : Sta i T (nw p) -> Sta (S i) T (nw (X1 p)).
Proof.
  intros H. inversion H; subst.
  - apply (Sf (S i) T). assumption.
  - apply (Sg (S b) T). assumption.
  - apply (Sh (S b) T). pl.
Qed.

Variables (mu:nat -> nat) (r:bool).
(* The bound for the age of a new base. *)
Definition Age I := I <= t2 + 2^S K \/ (r = true /\ 16*I <= 16*t2 + 15*2^S (S K)).

(* One frame: it closes, or a new base is born, or the word is the overflow word. *)
Lemma frm i T w : Bas V mu t1 t2 K r -> Frm i T w -> (T <= t2 -> i <= S K \/ Call t1 t2 K r T i) ->
  (T <= t2 /\ (t2 < T + 2^i -> i <= S K) /\ T + 2^i <= t2 + 2^S (S K) /\
    exists w', Sta (S i) (T + 2^i) w' /\
      forall R, hd R = S1 -> G (mu T) (Ac w R) (mu (T + 2^i)) (Bc w' R)) \/
  (exists lo hi, t2 <= lo /\ T <= lo /\ Age hi /\ Born V mu (mu T) (fun R => Ac w R) (S i) lo hi) \/
  (i = 0 /\ T = t2 /\ w = Gb 0 (V t2)).
Proof.
  intros [lt H1 H2 ok _ _ _ _] F ad. unfold Age.
  destruct F as [i T a|i T a|b T a c].
  - assert (hi : i <= S K) by (destruct (ad ltac:(lia)) as [|(_&_&?&_)]; lia).
    pose proof (ple _ _ hi). destruct (Nat.le_gt_cases (T + 2^i) t2) as [c2|c2].
    + left. split; [lia|]. split; [lia|]. split; [pl|]. destruct (Nat.le_gt_cases (T + 2^i) t1) as [c1'|c1'].
      * eexists. split; [apply (Sf (S i)), c1'|]. intros R HR. apply frame_f; [reflexivity|]. nor ok.
      * eexists. split; [apply (Sg i); lia|]. intros R HR. destruct (Nat.eq_dec T t1) as [->|c3].
        -- go (frame_f0 V mu i t1 (t1+2^i)). { split; [assumption|nor ok]. } apply c1, HR.
        -- destruct i; [pl|]. apply frame_f1 with t1; try pl. split; [assumption|nor ok].
    + destruct i as [|b]; [pl|]. destruct (Nat.eq_dec T t1) as [->|c3].
      * destruct (frame_f0h V mu b t1 (t1+2^S b) t2) as [[c4 g]|[c4 g]]; try pl;
          [split; [assumption|split; [assumption|nor ok]]| |].
        -- right; left. exists t2, (t1+2^S b). split; [lia|]. split; [lia|]. split; [lia|].
           exists b, (@nil bool), (t1+2^S b). split; [cbn; lia|]. split; [lia|]. right. intros R _. apply g.
        -- left. split; [lia|]. split; [lia|]. split; [pl|]. eexists. split; [apply (Sh b); pl|]. exact g.
      * destruct (frame_f2 V mu (S b) T (T+2^S b) t1 t2) as [(j&[= <-]&c4&g)|g]; try pl;
          [split; [assumption|split; [assumption|nor ok]]| |].
        -- left. split; [lia|]. split; [lia|]. split; [pl|]. eexists. split; [apply (Sh b); pl|]. exact g.
        -- right; left. exists t2, (T+2^S b). split; [lia|]. split; [lia|]. split; [lia|]. exact g.
  - assert (up : T + 2^i <= t2 + 2^S (S K)).
    { destruct (ad ltac:(lia)) as [h|(->&_)]; [pose proof (ple _ _ h); pl|lia]. }
    destruct (Nat.le_gt_cases (T + 2^i) t2) as [c2|c2].
    { left. split; [lia|]. split; [lia|]. split; [exact up|]. eexists. split; [apply (Sg i); lia|].
      intros R HR. go (frame_g V mu i T (T+2^i)). { nor ok. } apply c1, HR. }
    destruct i as [|b]; [right; right; replace T with t2 by pl; auto|].
    assert (ag : Age (T + 2^S b)).
    { unfold Age. destruct (ad ltac:(lia)) as [h|(h&?&_&_&?)]; [pose proof (ple _ _ h); lia|rewrite h; auto]. }
    destruct (Nat.eq_dec T t2) as [->|c3].
    { right; left. exists t2, (t2+2^S b). split; [lia|]. split; [lia|]. split; [exact ag|].
      exists b, (@nil bool), (t2+2^b). split; [cbn; lia|]. split; [pl|]. left. intros R _.
      apply frame_g0; [reflexivity|]. split; [assumption|nor ok]. }
    destruct (Nat.le_gt_cases t2 (T + 2^b)) as [c4|c4].
    + right; left. exists t2, (T+2^S b). split; [lia|]. split; [lia|]. split; [exact ag|].
      exists b, (@nil bool), (T+2^S b). split; [cbn; lia|]. split; [lia|]. right. intros R _.
      apply frame_g1_call with t2; try pl. split; [assumption|nor ok].
    + left. split; [lia|]. split.
      { intros _. destruct (ad ltac:(lia)) as [|(h&_&_&?&_)]; [assumption|]. injection h as ->. lia. }
      split; [exact up|]. eexists. split; [apply (Sh b); pl|]. intros R HR.
      apply frame_g1_late with t2; try pl; [split; [assumption|nor ok]|exact HR].
  - right; left. exists T, (T+2^b). split; [lia|]. split; [lia|]. split; [left; lia|].
    exists b, (@nil bool), (T+2^b). split; [cbn; lia|]. split; [pl|]. left. intros R _.
    apply frame_h; [reflexivity|]. nor ok.
Qed.
End Frame.

(** ** New bases *)
(* The digits v that can stand behind the root [Rb r]; the claim about these class words, with fuel m. *)
Definition good (r:bool) k v := v < 2^k /\
  (if r then 4 <= k -> 16*v < 15*2^k else 0 < k -> 2*v < 2^k).
Definition CL m := forall r k v, good r k v -> Sp1 k 0 m (nw (dig k (Rb r) v)).

Lemma birth V mu t1 t2 K r M T n lo hi k : Bas V mu t1 t2 K r -> (forall m, m < M -> CL m) ->
  0 < mu T <= M -> t2 <= lo -> T <= lo -> Age t2 K r hi -> Born V mu (mu T) k n lo hi ->
  exists l' s' W' gs m', s' <= 1 /\ m' < mu T /\ Sp l' s' m' W' /\ length gs + l' = K + n /\
    S (S K) <= l' /\ S (S (length gs)) <= n /\
    forall R, hd R = S1 -> G (mu T) (k R) m' (Bc (X0 W') (ctx gs R)).
Proof.
  intros B C HM Hl Hl' Ha (e&gs&I&a1&a2&a3).
  assert (Hm : mu I <= mu T - 1) by (apply (Bas_mu _ _ _ _ _ _ _ _ B); destruct Ha; pl).
  destruct (C (mu I) ltac:(lia) r (S (S K)) (I - S t2)) as (Q1&m1&q1&q2).
  { split; [destruct Ha; pl|]. destruct r; intros _; destruct Ha as [|[]]; try discriminate; pl. }
  assert (Q : Sp (S (S K)) 0 (mu I) (nw (V I))).
  { replace I with (S t2 + (I - S t2)) at 2 by lia. rewrite (b_dg _ _ _ _ _ _ B). apply Sp1_Sp. exists Q1, m1; auto. }
  rewrite <-(b_dg _ _ _ _ _ _ B) in q1. replace (S t2 + (I - S t2)) with I in q1 by lia.
  destruct a3 as [g|g].
  - exists (e + S (S K)), 0, (x1 e (nw (V I))), gs, (mu I).
    split; [lia|]. split; [lia|]. split; [apply Sp_x1n, Q|]. split; [lia|]. split; [lia|]. split; [lia|]. exact g.
  - exists (e + S (S K)), 1, (x0 e Q1), gs, m1. pose proof (proj1 q1).
    split; [lia|]. split; [lia|]. split; [apply Sp_x0n; [exact q2|lia]|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros R HR. go g. apply (TK_dn (S e) _ _ _ _ q1). auto.
Qed.

(** ** Runs *)
(* From k the machine gets (as far as the fuel goes) to a word X' with P behind the head. *)
Definition Gx (P:nat -> side -> Prop) m (k:side -> Q*tape) := exists X' m', P m' X' /\
  forall R, hd R = S1 -> G m (k R) m' (Bc X' R).
Lemma Gx_back P m k m' k' : (forall R, hd R = S1 -> G m (k R) m' (k' R)) -> Gx P m' k' -> Gx P m k.
Proof.
  intros H (X'&m1&H1&H2). exists X', m1. split; [exact H1|]. intros R HR. go (H R HR). apply H2, HR.
Qed.

(* What is needed at the end of a run. *)
Definition Ex P (st0:side -> side) c q M := forall V mu t1 t2 K r l s i T w,
  Bas V mu t1 t2 K r -> S (S l) <= K -> s <= 1 -> Sp l s (mu 0) (V 0) -> (i = 0 -> T = 0) ->
  Sta V t1 t2 i T w -> (t2 < T -> i <= S K) -> (T <= t2 -> i <= S K \/ Call t1 t2 K r T i) ->
  c <= l+i -> q <= 2^l -> mu T <= M -> Gx P (mu T) (fun R => Bc w (st0 R)).

Section Run.
Variables (P:nat -> side -> Prop) (st:nat -> side -> side) (c q M:nat).
Hypothesis HP : forall X, P 0 X.
Hypothesis st_step : forall J p R, Bc (nw p) (st (S J) R) -[tm]->* Ac (nw (X1 p)) (st J R).
Hypothesis st_hd : forall J R, hd R = S1 -> hd (st J R) = S1.
Hypothesis C : forall m, m < M -> CL m.
Local Hint Resolve st_hd : core.

Lemma Gx_0 k : Gx P 0 k.
Proof. exists blank, 0. split; [apply HP|]. intros; apply G_0. Qed.

(* A base in front of the groups gs and J steps. *)
Lemma run m : m <= M -> forall l s W gs J, s <= 1 -> Sp l s m W -> length gs <= l ->
  (m <= J \/ Ex P (st 0) c q M) -> c <= l + length gs + J -> q <= 2^l ->
  Gx P m (fun R => Bc (X0 W) (ctx gs (st J R))).
Proof.
  induction m as [m ih] using strong_induction. intros HM l s W gs J Hs HW Hgs HJ Hc Hq.
  destruct (Sp_bas _ _ _ _ HW Hs) as (V&mu&t1&t2&K&r&<-&<-&B&lK&rad).
  assert (key : forall n gs J i T w, length gs + J = n -> Sta V t1 t2 i T w -> (i = 0 -> T = 0) ->
    (t2 < T -> i <= S K) -> T + s <= 2^i -> 2^i <= T + 2^l -> (gs = [] \/ i + length gs <= l) -> mu T <= mu 0 ->
    (mu T <= J \/ Ex P (st 0) c q M) -> c <= l + i + length gs + J ->
    Gx P (mu T) (fun R => Bc w (ctx gs (st J R)))).
  { clear gs J Hgs HJ Hc.
    induction n; intros gs J i T w Hn HS H0 Hh b1 b2 b3 Hm HJ Hc.
    - destruct gs; [|discriminate]. cbn [length] in *. replace J with 0 in * by lia. destruct HJ as [HJ|HJ].
      { replace (mu T) with 0 by lia. apply Gx_0. }
      eapply HJ; try eassumption; try lia.
      intros h. destruct (rad T i b1 b2 h) as [|[|]]; [left; lia..|right; assumption].
    - destruct (Nat.eq_dec (mu T) 0) as [->|Hz]; [apply Gx_0|].
      (* a step, with gs' and J' behind it *)
      assert (step : forall gs' J', length gs' + J' = n -> (gs' = [] \/ S i + length gs' <= l) ->
        (mu T <= S J' \/ Ex P (st 0) c q M) -> c <= l + S i + length gs' + J' ->
        (forall p R, Bc (nw p) (ctx gs (st J R)) -[tm]->* Ac (nw (X1 p)) (ctx gs' (st J' R))) ->
        Gx P (mu T) (fun R => Bc w (ctx gs (st J R)))).
      { intros gs' J' Hn' b3' HJ' Hc' Hst. destruct (Sta_grow _ _ _ K _ _ _ HS Hh) as (p&->&F).
        apply Gx_back with (m' := mu T) (k' := fun R => Ac (nw (X1 p)) (ctx gs' (st J' R)));
          [intros R _; eapply G_e; [apply Hst|apply G_r]|].
        assert (ad : T <= t2 -> i <= S K \/ Call t1 t2 K r T i).
        { intros h. destruct (rad T i b1 b2 h) as [|[|]]; [left; lia..|right; assumption]. }
        destruct (frm _ _ _ _ _ _ _ _ _ B F ad) as [(c1'&c2&c3&w'&HS'&g)|[(lo&hi&c1'&c2&c3&c4)|(c1'&c2&_)]].
        - eapply Gx_back; [intros R HR; apply g; auto|].
          assert (mu (T+2^i) <= mu T - 1) by (apply (Bas_mu _ _ _ _ _ _ _ _ B); pl).
          apply IHn with (i := S i); try assumption; try pl.
          { intros h. specialize (c2 h). destruct (rad T i b1 b2 c1') as [|[|(h'&_)]]; lia. }
          destruct HJ'; [left; lia|right; assumption].
        - assert (Hz' : 0 < mu T <= M) by lia.
          destruct (birth _ _ _ _ _ _ M _ _ _ _ _ B C Hz' c1' c2 c3 c4)
            as (l'&s'&W'&gs2&m'&d1&d2&d3&d4&d5&d6&d7).
          assert (i <= S (S K)).
          { destruct (Nat.le_gt_cases T t2) as [h|h]; [destruct (ad h) as [|(h'&_)]; lia|specialize (Hh h); lia]. }
          pose proof (ple l l' ltac:(lia)).
          apply Gx_back with (m' := m') (k' := fun R => Bc (X0 W') (ctx (gs2++gs') (st J' R)));
            [intros R HR; rewrite ctx_app; apply d7; auto|].
          apply ih with (l := l') (s := s'); try assumption; rewrite ?length_app; try lia.
          all: try (destruct HJ'; [left; lia|right; assumption]).
          all: destruct b3' as [->|]; cbn [length]; lia.
        - specialize (H0 c1'). pose proof (b_lt _ _ _ _ _ _ B). lia. }
      destruct gs as [|x gs]; cbn [length] in *.
      + destruct J as [|J]; [lia|].
        apply (step [] J); [cbn; lia|left; reflexivity|exact HJ|cbn; lia|intros p R; apply st_step].
      + assert (b3' : S i + length gs <= l) by (destruct b3; [discriminate|lia]). destruct x.
        * apply (step gs J); [lia|right; exact b3'|destruct HJ; [left; lia|right; assumption]|lia|].
          intros p R. apply r_step.
        * destruct (Sta_grow _ _ _ K _ _ _ HS Hh) as (p&->&_). pose proof (ple (S i) l ltac:(lia)).
          eapply Gx_back; [intros R _; eapply G_e; [apply r_pop|apply G_r]|].
          apply (IHn gs J (S i)); try assumption; try pl. apply Sta_pop, HS. }
  apply (key _ gs J 0 0 (X0 (V 0)) eq_refl); try assumption; try pl. apply (Sf V t1 t2 0 0). lia.
Qed.
End Run.

(** ** The ticks of a frame word *)
(* The bounds for the number s of ticks that are gone. *)
Definition Sb t2 K i T s := (i = 0 -> s <= T + 2^K) /\ (1 <= i -> 2*s <= T + 2^K /\ 2*s <= t2 + 2 + 2^K).

(* From the words that can tick to all words. *)
Lemma xmsp V mu t1 t2 K r i T lam s w : Bas V mu t1 t2 K r -> Frm V t1 t2 K i T w -> lam <= K+i ->
  Sb t2 K i T s -> (~ (i = 0 /\ T = t2) -> Sp1 lam s (mu T) w) -> Sp lam s (mu T) w.
Proof.
  intros B F Hl Hs H. destruct (Nat.eq_dec i 0) as [->|]; [|apply Sp1_Sp, H; lia].
  destruct (Nat.eq_dec T t2) as [->|]; [|apply Sp1_Sp, H; lia].
  destruct (b_w2 _ _ _ _ _ _ B) as (b&k&w1&w2&w3&w4). pose proof (b_lt _ _ _ _ _ _ B).
  pose proof (proj1 Hs eq_refl). pose proof (ple _ _ Hl). inversion F; subst; [lia|].
  exists (two b k 0), 0. split; [cbn; rewrite w1; reflexivity|]. cbn [Bd]. rewrite Nat.add_0_r in *. lia.
Qed.

Lemma xm M : (forall m, m < M -> CL m) -> forall q, q <= M -> forall V mu t1 t2 K r i T w lam s,
  Bas V mu t1 t2 K r -> Frm V t1 t2 K i T w -> mu T = q -> (T <= t2 -> i <= S K \/ Call t1 t2 K r T i) ->
  lam <= K+i -> Sb t2 K i T s -> ~ (i = 0 /\ T = t2) -> Sp1 lam s (mu T) w.
Proof.
  intros C q. induction q as [q ih] using strong_induction.
  intros HM V mu t1 t2 K r i T w lam s B F Hq ad Hl sb Hne.
  destruct (Nat.eq_dec (mu T) 0) as [->|Hz]; [exists w, 0; split; [apply TK_0|apply Sp_0]|].
  destruct (frm _ _ _ _ _ _ _ _ _ B F ad) as [(c1'&c2&c3&w'&HS'&g)|[(lo&hi&c1'&c2&c3&c4)|(c1'&c2&_)]].
  - assert (Hm : mu (T+2^i) <= mu T - 1) by (apply (Bas_mu _ _ _ _ _ _ _ _ B); pl).
    exists w', (mu (T+2^i)). split; [split; assumption|].
    assert (F' : Frm V t1 t2 K i (T+2^i) w') by (apply Sta_frm; assumption).
    assert (sb' : Sb t2 K i (T+2^i) (S s)).
    { destruct sb as [sb1 sb2]. split; intros h; [subst i; specialize (sb1 eq_refl); pl|].
      specialize (sb2 h). pose proof (ple 1 i h). pl. }
    eapply xmsp; try eassumption. intros hn. eapply (ih (mu (T+2^i))); try eassumption; try reflexivity; try lia.
    intros h. destruct (ad c1') as [|(->&_&_&h3&_)]; [left; assumption|pl].
  - assert (Hz' : 0 < mu T <= M) by lia.
    destruct (birth _ _ _ _ _ _ M _ _ _ _ _ B C Hz' c1' c2 c3 c4) as (l'&s'&W'&gs&m'&d1&d2&d3&d4&d5&d6&d7).
    pose proof (proj2 sb ltac:(lia)) as hs2. pose proof (b_up _ _ _ _ _ _ B) as up'.
    pose proof (ple _ _ (b_1 _ _ _ _ _ _ B)) as pos. pose proof (ple _ _ d5) as ql.
    assert (hi2 : i <= S (S K)).
    { destruct (Nat.le_gt_cases T t2) as [h|h]; [destruct (ad h) as [|(h'&_)]; lia|].
      pose proof (b_lt _ _ _ _ _ _ B). inversion F; subst; try lia.
      assert (b <= S K) by (apply (Nat.pow_le_mono_r_iff 2); lia). lia. }
    destruct (run (fun m X => Sp lam (S s) m X) (fun J R => x1 J R) (S lam) (S s) m'
      (fun X => Sp_0 _ _ X)) with (m := m') (l := l') (s := s') (W := W') (gs := gs) (J := 0)
      as (X'&m2&g1&g2); try assumption; try lia.
    + intros J p R. apply r_step.
    + intros J R. apply hd_x1.
    + intros m Hm. apply C. lia.
    + right. assert (Hm : m' < q) by lia. clear - ih C HM Hm.
      intros V mu' t1 t2 K r l s1 i T w B lK hs1 hW h0 HS hh ad hc hq hm.
      pose proof (ple _ _ lK) as q4. destruct i as [|i].
      * specialize (h0 eq_refl). subst T. inversion HS; subst. eexists _, _.
        split; [eapply Sp_x0_free with (s := s1); [exact hW|lia..]|]. intros R _. apply G_r.
      * assert (F : Frm V t1 t2 K i T w) by (apply Sta_frm; [exact HS|lia]).
        assert (sb1 : Sb t2 K i T (S s)) by (split; pl).
        exists w, (mu' T). split; [|intros R _; apply G_r].
        eapply xmsp; try eassumption; try lia. intros hn.
        eapply (ih (mu' T)); try eassumption; try reflexivity; try lia.
        intros h. left. destruct (ad h) as [|(h'&_)]; lia.
    + pl.
    + exists X', m2. split; [|exact g1]. split; [pose proof (proj1 (g2 (const S1) eq_refl)); lia|].
      intros R HR. go (d7 R HR). apply g2, HR.
  - destruct Hne; auto.
Qed.

(** ** Class words *)
(* A frame word over a class word: the first tick is a run of b steps and a pop. *)
Lemma cl_frame m j b y : (forall m', m' < m -> CL m') -> Sp1 j 0 m y -> Sp1 (S (S (j+b))) 0 m (Fb (S b) y).
Proof.
  intros C (y'&m1&[h0 h1]&h2). destruct (Nat.eq_dec m 0) as [->|Hz]; [exists y, 0; split; [apply TK_0|apply Sp_0]|].
  destruct (run (fun m X => Sp (S (S (j+b))) 1 m X) (fun J R => x1 J (P0 R)) (j+b) 1 m1
    (fun X => Sp_0 _ _ X)) with (m := m1) (l := j) (s := 1) (W := y') (gs := @nil bool) (J := b)
    as (X'&m2&g1&g2); try assumption; cbn [length]; try lia.
  - intros J p R. apply r_step.
  - intros J R _. apply hd_x1. reflexivity.
  - intros m' Hm. apply C. lia.
  - right. clear - C h0 Hz. intros V mu t1 t2 K r l s1 i T w B lK hs1 hW h0' HS hh ad hc hq hm.
    destruct (Sta_grow _ _ _ K _ _ _ HS hh) as (p&->&F). pose proof (ple _ _ lK) as q4.
    assert (sb1 : Sb t2 K i T 1) by (split; pl).
    exists (nw (X1 p)), (mu T). split; [|intros R _; ru r_pop; apply G_r].
    eapply xmsp; try eassumption; try lia. intros hn.
    eapply (xm m1) with (q := mu T); try eassumption; try reflexivity; try lia. intros m' Hm. apply C. lia.
  - pl.
  - exists X', m2. split; [|exact g1]. split; [pose proof (proj1 (g2 (const S1) eq_refl)); lia|].
    intros R HR. ru desc_f. go h1. ru r_tick. apply g2, HR.
Qed.

(* The words with at most three digits, all 1, over the root (1, 1). *)
Lemma cl_ones m i : (forall m', m' < m -> CL m') -> i <= 2 -> Sp1 (S i) 0 m (Fb (S i) blank).
Proof.
  intros C Hi. destruct (sched (one 0) 0 m blank) as (V&mu&e1&e2&B); [reflexivity|cbn; lia|].
  cbn [wt] in B. rewrite <-e1, <-e2.
  eapply (xm m) with (q := mu 0) (T := 0) (i := i); try exact B; try eassumption; cbn; try lia.
  - apply Ff. lia.
  - split; lia.
Qed.

(* [good] for the word with a digits 1 behind [dig j _ w]. *)
Definition Gc (r:bool) j w a := if r then 4 <= a+j -> 16*(S w * 2^a) < 15*(2^j*2^a) + 16
  else 0 < a+j -> 2*(S w * 2^a) < 2^j*2^a + 2.

Lemma cl_in m r : (forall m', m' < m -> CL m') -> forall j w a, w < 2^j -> Gc r j w a ->
  Sp1 (a+j) 0 m (nw (x1 a (dig j (Rb r) w))).
Proof.
  intros C. induction j; intros w a Hw Hg.
  - replace w with 0 in * by (cbn in Hw; lia). unfold dig, Gc in *; cbn [Dn] in *. rewrite Nat.add_0_r in *.
    destruct r; destruct a as [|i]; unfold Rb.
    + exists (X1 blank), (m-1). split; [apply TK_d0|]. exists (one 1), 0. split; [reflexivity|]. cbn; lia.
    + apply cl_ones; [exact C|]. destruct (Nat.le_gt_cases i 2); [assumption|].
      specialize (Hg ltac:(lia)). pose proof (ple 4 (S i) ltac:(lia)). cbn in *; lia.
    + exists (P4 1), (m-1). split; [apply (P4_fr 0); lia|]. exists (one 1), 2. split; [|cbn; lia].
      exists (P4 2), (m-1-1). split; [apply (P4_fr 1); lia|]. exists (P4 3), (m-1-1-1).
      split; [apply (P4_fr 2); lia|reflexivity].
    + specialize (Hg ltac:(lia)). pose proof (ple 1 (S i) ltac:(lia)). cbn in *; lia.
  - rewrite Nat.pow_succ_r' in Hw. destruct (Nat.Even_or_Odd w) as [[w' ->]|[w' ->]].
    + assert (Hy : Sp1 (0+j) 0 m (nw (x1 0 (dig j (Rb r) w')))).
      { apply IHj; [lia|]. unfold Gc in *. rewrite Nat.pow_succ_r' in Hg. rewrite Nat.pow_0_r.
        destruct r; intros h; specialize (Hg ltac:(lia)); pose proof (Nat.pow_nonzero 2 a ltac:(lia)); nia. }
      unfold dig; cbn [Dn]; rewrite D1_even; fold (dig j (Rb r) w'). destruct a as [|b].
      * apply Sp1_x0, Hy.
      * replace (S b + S j) with (S (S (j+b))) by lia. apply (cl_frame m j b (nw (dig j (Rb r) w'))); assumption.
    + rewrite Nat.add_1_r in *. unfold dig; cbn [Dn]; rewrite D1_odd; fold (dig j (Rb r) w').
      rewrite <-x1_S, <-plus_n_Sm. apply (IHj w' (S a)); [lia|].
      unfold Gc in *. rewrite Nat.pow_succ_r' in *. destruct r; intros h; specialize (Hg ltac:(lia)); nia.
Qed.

(* The first hit of every class word is known, with any fuel. *)
Lemma class m : CL m.
Proof.
  induction m as [m ih] using strong_induction. intros r k v [H1 H2].
  apply (cl_in m r ih k v 0 H1). unfold Gc. destruct r; cbn [Nat.pow Nat.add]; lia.
Qed.

(** ** The machine *)
Lemma run_root m l X : Sp l 0 m X -> Al m (Bc (X0 X) (K0 blank)).
Proof.
  intros H. destruct (run (fun m _ => m = 0) (fun _ _ => K0 blank) 0 0 m (fun _ => eq_refl))
    with (m := m) (l := l) (s := 0) (W := X) (gs := @nil bool) (J := m) as (X'&m2&->&g); cbn; try lia; auto.
  - intros _ p _. apply r_root.
  - intros m' _. apply class.
  - eapply G_Al, (g (const S1)). reflexivity.
Qed.

Lemma Al_nonhalt c c' : c -[tm]->* c' -> (forall m, Al m c') -> ~ halts tm c.
Proof.
  intros H Ha [n [ch [H1 H2]]]. apply evstep_multistep in H as [k H].
  destruct (Al_back k (S n) c c' H (Ha _)) as [d Hd]. apply multistep_last in Hd as (e&H3&H4).
  rewrite (multistep_deterministic _ _ _ _ _ H3 H1) in H4. exact (halted_no_step _ _ _ H2 H4).
Qed.

Lemma nonhalt_A : ~ halts tm c0.
Proof.
  eapply Al_nonhalt with (c' := Bc (X0 (x1 1 (nw (X1 (X0 (X0 (X0 blank))))))) (K0 blank)); [es|].
  intros m. apply (run_root m 5). apply (Sp_x1n 4 m _ 1), Sp1_Sp. apply (class m false 4 1). split; cbn; lia.
Qed.

(* The same table started in state B: (4) becomes (1, 1, 1) and then the overflow word (5). *)
Lemma nonhalt_B : ~ halts tm (B;; tape0).
Proof.
  eapply Al_nonhalt with (c' := Bc (X0 (i1 (i1 (i1 blank)))) (K0 blank)); [es|].
  intros m. apply (run_root m 0). exists (one 1), 2. split; [|cbn; lia].
  exists (P4 2), (m-1). split; [apply (P4_fr 1); lia|]. exists (P4 3), (m-1-1).
  split; [apply (P4_fr 2); lia|reflexivity].
Qed.

Definition ren q := match q with A => B | B => C | C => D | D => E | E => F | F => A end.
Lemma tm'_perm : Perm tm' tm ren.
Proof.
  split; [intros q s H; destruct q, s; cbv in H |- *; congruence
         |intros q s w d q' H; destruct q, s; cbv in H |- *; inversion H; subst; reflexivity].
Qed.

Theorem nonhalt1 : ~ halts (TM_from_str "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA") c0.
Proof. exact nonhalt_A. Qed.
Theorem nonhalt2 : ~ halts (TM_from_str "1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB") c0.
Proof. exact (perm_nonhalt _ _ ren A tape0 tm'_perm nonhalt_B). Qed.
End BlockWords.
Print Assumptions BlockWords.nonhalt1.
Print Assumptions BlockWords.nonhalt2.
