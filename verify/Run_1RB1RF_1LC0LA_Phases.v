(* 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE: many phases at once.

   In one phase a block k of the list becomes 2k - k' or (3k - k')/2 up to a carry, where k' is the next block; which of the two, and the
   carries, depend on the low bits of the blocks. So n phases are decided by the low n bits of every block, and then each new block is one
   combination of n+1 old ones (combs). lo and up are bounds that show that no block runs out meanwhile. A phase in which a large block runs
   out is done alone (event, headout), and the short end of the list is run by the program of Run_1RB1RF_1LC0LA.v.

   halts_of_rounds : goP f0 init = Cont s c -> rounds j n fuel pf lim s = HALT -> halts tm c0.     (no axioms)

   This file does NOT prove that the machine halts: the second hypothesis is not evaluated in Coq. Extracted to OCaml (Run_1RB1RF_1LC0LA_Extraction.v),
   the program gives the lists of the C++ run from blank tape up to phase 100,000, and from its saved state at phase 3,249,990 the same list at phase
   3,249,997 and HALT in the next phase. A run from blank tape to the halt was started on 26 December 2026. *)
From BusyCoq Require Import Individual62.
Require Import List Bool PeanoNat NArith ZArith Lia ZifyN ZifyNat ZifyBool Zify.
From BusyCoq Require Import Run_1RB1RF_1LC0LA.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_post_hook ::= Z.div_mod_to_equations.
Local Opaque N.add N.sub N.mul N.div2.
(* One block in one phase, in numbers. s: mode before the separator n; k: the block.
   It takes tkz from the block before it, grows to gnz + 2, and nxz is the mode after it. *)
Definition car s := match s with H true => 1 | _ => 0 end.
Definition isD s := match s with D => true | _ => false end.
Definition full s n := eqb (isD s) (Z.odd n).
Definition c2 s n := Z.div2 n - (if andb (isD s) (negb (Z.odd n)) then 3 else 2).
Definition tkz s n k := if full s n then k - car s else Z.div2 (k + car s).
Definition gnz s n k := (if full s n then 2*k else 3 * Z.div2 (k + car s)) + c2 s n.
Definition nxz s n k := if full s n then D else H (Z.odd (k + car s)).
Definition PH g0 s X tk X' := forall g F, g0 <= Z.of_nat g -> tk + 2 <= Z.of_nat g ->
  To (Bm,out s X,o::o::u g F) (Rm,z::t::X',o::u (g - Z.to_nat tk - 1) F).

Lemma blk_z s n k g : 1 <= n -> 2 <= k -> tkz s n k + 2 <= g ->
  blk s (Z.to_N n) (Z.to_N k) (Z.to_N g) = inl (nxz s n k, Z.to_N (gnz s n k + 2), Z.to_N (g - tkz s n k)).
Proof.
  intros Hn Hk. unfold blk, nxz, gnz, tkz, full, c2; cbv zeta beta.
  pose proof (Zdiv2_odd_eqn n) as En. pose proof (N.div2_odd (Z.to_N n)) as En'.
  assert (On : N.odd (Z.to_N n) = Z.odd n) by (rewrite <- (Z2N.id n) at 2 by lia; destruct (Z.to_N n) as [|[]]; reflexivity).
  assert (Ok : forall k, 0 <= k -> N.odd (Z.to_N k) = Z.odd k) by (intros x Hx; rewrite <- (Z2N.id x) at 2 by lia; destruct (Z.to_N x) as [|[]]; reflexivity).
  pose proof (Zdiv2_odd_eqn k) as Ek. pose proof (N.div2_odd (Z.to_N k)) as Ek'. rewrite Ok in * by lia.
  pose proof (Zdiv2_odd_eqn (k+1)) as E1. pose proof (N.div2_odd (Z.to_N k + 1)) as E1'.
  replace (Z.to_N k + 1)%N with (Z.to_N (k+1)) in * by lia. rewrite Ok in * by lia.
  destruct (Z.odd n) eqn:O1, s as [|[]]; cbn [isD car eqb andb negb N.b2n] in *; rewrite ?Z.add_0_r; intro Hg.
  all: match goal with |- context [if (?x <=? ?y)%N then _ else _] => destruct (N.leb_spec x y) as [L|L] end.
  all: rewrite ?Ok by lia.
  all: try (repeat f_equal; clear -En En' Ek Ek' E1 E1' Hn Hk Hg L; destruct (Z.odd k), (Z.odd (k+1)); cbn [N.b2n] in *; lia).
  all: exfalso; clear -En En' Ek Ek' E1 E1' Hn Hk Hg L; destruct (Z.odd k), (Z.odd (k+1)); cbn [N.b2n] in *; lia.
Qed.
Lemma cell_PH g0 g0' s n k X tk X' : 1 <= n -> 2 <= k -> 0 <= tk -> PH g0 (nxz s n k) X tk X' ->
  g0 <= gnz s n k + 2 -> tk <= gnz s n k ->
  PH g0' s (b (Z.to_nat n) (o::a (Z.to_nat k) X)) (tkz s n k) (b 5 (o::a (Z.to_nat (gnz s n k - tk)) X')).
Proof.
  intros Hn Hk Ht HP H0 H1 g F _ Hg.
  assert (0 <= tkz s n k) by (unfold tkz, car; destruct (full s n), s as [|[]]; rewrite ?Z.div2_div; lia).
  pose proof (blk_ok s (Z.to_N n) (Z.to_N k) (N.of_nat g) X F ltac:(lia) ltac:(lia)) as R; cbv zeta in R.
  replace (N.of_nat g) with (Z.to_N (Z.of_nat g)) in R by lia.
  rewrite blk_z in R by assumption. rewrite !Z_N_nat, Nat2Z.id in R.
  eapply To_trans; [exact R|]. eapply To_trans; [apply HP; lia|].
  replace (Z.to_nat (gnz s n k + 2) - Z.to_nat tk - 1)%nat with (1 + Z.to_nat (gnz s n k - tk))%nat by lia.
  replace (Z.to_nat (Z.of_nat g - tkz s n k)) with (1 + (g - Z.to_nat (tkz s n k) - 1))%nat by lia.
  apply back.
Qed.
Lemma PH_weak g0 g1 s X tk X' : g0 <= g1 -> PH g0 s X tk X' -> PH g1 s X tk X'.
Proof. intros ? HP g F ? ?. apply HP; lia. Qed.

(* the first block *)
Definition hs r := if r =? 0 then D else H (negb (r =? 1)).
Lemma head_PH m k g0 X tk X' : 1 <= m -> 0 <= k -> 0 <= tk ->
  let r := k mod 3 in let G := 4*(k/3) + m + (if r =? 0 then 0 else 1) in
  PH g0 (hs r) X tk X' -> g0 <= G -> tk + 2 <= G ->
  To (Bm,a (Z.to_nat k) X,o::o::u (Z.to_nat m) []) (Bm,a (Z.to_nat (G-tk-2)) X',o::o::u 2 []).
Proof.
  intros Hm Hk Ht r G HP H0 H1.
  assert (To (Bm,a (Z.to_nat k) X,o::o::u (Z.to_nat m) []) (Bm,out (hs r) X,o::o::u (Z.to_nat G) [])) as R.
  { replace (Z.to_nat k) with (3 * Z.to_nat (k/3) + Z.to_nat r)%nat by lia. replace (Z.to_nat m) with (1+(Z.to_nat m-1))%nat by lia.
    eapply To_trans; [apply headCycs|]. subst G. assert (r = 0 \/ r = 1 \/ r = 2) as [Q|[Q|Q]] by lia; rewrite Q in *; cbn [Z.eqb Pos.eqb hs negb out].
    - replace (Z.to_nat _) with 0%nat at 1 by lia. match goal with |- To (_,_,o::o::u ?x _) (_,_,o::o::u ?y _) => replace y with x by lia end. apply To_refl.
    - change (Z.to_nat 1) with 1%nat. match goal with |- To _ (_,_,o::o::u ?y _) => replace y with (2+(Z.to_nat m-1+4*Z.to_nat (k/3)))%nat by lia end. apply headOne.
    - change (Z.to_nat 2) with 2%nat. match goal with |- To _ (_,_,o::o::u ?y _) => replace y with (2+(Z.to_nat m-1+4*Z.to_nat (k/3)))%nat by lia end. apply (headOne _ (o::z::t::X)). }
  eapply To_trans; [exact R|]. eapply To_trans; [apply HP; lia|].
  replace (Z.to_nat G - Z.to_nat tk - 1)%nat with (1 + Z.to_nat (G-tk-2))%nat by lia.
  eapply To_trans; [apply backLast|]. apply headIn.
Qed.

(* The end of the list, one phase by single steps of the program. Below its first counter stands "E true": the counter may be larger than p. *)
Definition clean (l:list I) := forallb (fun i => match i with E true => false | _ => true end) l.
Fixpoint goQ fuel (c:Ci) : option (N * list I) := match c with
  | (Rm,K z::K t::X,[K o;U p;E true]) => Some (p,X)
  | _ => match fuel with 0%nat => None | Datatypes.S fuel => match next c with Go c => goQ fuel c | _ => None end end end.
Definition phQ fuel s X g : option (Z * list I) :=
  if andb (clean X) (0 <=? g) then match goQ fuel (Bm,outI s X,[K o;K o;U (Z.to_N g);E true]) with
    | Some (p,X') => let p := Z.of_N p in if andb (clean X') (p+1 <=? g) then Some (g-p-1,X') else None
    | None => None end
  else None.
Lemma clean_de rho rho' l : rho false = rho' false -> clean l = true -> de rho l = de rho' l.
Proof.
  intro R. induction l as [|x l IH]; [reflexivity|]. cbn [clean forallb]. intro C. apply andb_prop in C as [C1 C2].
  destruct x as [| | | |[]]; cbn [de]; rewrite ?IH by exact C2; try reflexivity; [discriminate|exact R].
Qed.
Lemma goQ_ok rho fuel : forall c p X, goQ fuel c = Some (p,X) -> To (dec rho c) (Rm,z::t::de rho X,o::u (N.to_nat p) (rho true)).
Proof.
  induction fuel as [|fuel IH]; intros c p X; unfold goQ; fold goQ.
  all: assert (L : forall r : option (N * list I), (r = Some (p,X) -> To (dec rho c) (Rm,z::t::de rho X,o::u (N.to_nat p) (rho true))) ->
    match c with (Rm,K z::K t::X,[K o;U p;E true]) => Some (p,X) | _ => r end = Some (p,X) -> To (dec rho c) (Rm,z::t::de rho X,o::u (N.to_nat p) (rho true))).
  1,3: intros r Hr; destruct c as [[[] l] q]; try exact Hr; destruct l as [|[[]| | | |] [|[[]| | | |] l]]; try exact Hr;
    destruct q as [|[[]| | | |] [|[| | |p'|] [|[| | | |[]] [|? ?]]]]; try exact Hr; intro Q; injection Q as <- <-; apply To_refl.
  - apply L. discriminate.
  - apply L. pose proof (next_ok rho c) as G. destruct (next c); try discriminate. intro Q. eapply To_trans; [exact G|]. apply IH; exact Q.
Qed.
Lemma phQ_ok fuel s X g tk X' rho : phQ fuel s X g = Some (tk,X') -> 0 <= tk /\ PH g s (de rho X) tk (de rho X').
Proof.
  unfold phQ. destruct (clean X) eqn:C1, (Z.leb_spec 0 g); cbn [andb]; try discriminate.
  destruct (goQ _ _) as [[p Y]|] eqn:G; [|discriminate]. destruct (clean Y) eqn:C2, (Z.leb_spec (Z.of_N p+1) g); cbn [andb]; try discriminate.
  intro Q; injection Q as <- <-. split; [lia|]. intros g' F Hg _.
  set (rho' := fun i:bool => if i then u (g' - Z.to_nat g) F else rho false).
  apply (goQ_ok rho') in G. cbn [dec de] in G. rewrite outI_ok in G. subst rho'. cbn beta iota in G. rewrite <- !rep_add in G.
  rewrite (clean_de rho (fun i:bool => if i then u (g' - Z.to_nat g) F else rho false) X), (clean_de rho (fun i:bool => if i then u (g' - Z.to_nat g) F else rho false) Y) by (reflexivity || assumption).
  replace (N.to_nat (Z.to_N g) + (g' - Z.to_nat g))%nat with g' in G by lia.
  replace (g' - Z.to_nat (g - Z.of_N p - 1) - 1)%nat with (N.to_nat p + (g' - Z.to_nat g))%nat by lia. exact G.
Qed.

(* A large block k is known as r + sum of c_j w_j, where w_j is the high part of the j-th block from it at the start; r is small.
   lo, up: lo 2^e <= k, and the next block is at most up 2^e. *)
Inductive cell := C (n r:Z) (cs:list Z) (e lo up:Z).
Fixpoint dot (cs ws:list Z) := match cs, ws with c::cs, w::ws => c*w + dot cs ws | _, _ => 0 end.
Fixpoint psub p q := match p, q with [], q => map Z.opp q | p, [] => p | x::p, y::q => x-y :: psub p q end.
Fixpoint halve l := match l with [] => Some [] | c::l => if Z.odd c then None else match halve l with Some l => Some (Z.div2 c::l) | None => None end end.
Definition upd c hc tc := psub (map (Z.mul c) hc) (0::tc).
Inductive res := Ok (tr:Z) (tc:list Z) (l:list cell) (X:list I) | Bad (i:Z).
Definition nup s n up := if full s n then up else Z.div2 up + 1.
Definition ngu s n e up := (if full s n then 2*up else 3*(Z.div2 up + 1)) + Z.shiftr (c2 s n) e + 1.
Fixpoint pass fuel s gq ge (l:list cell) X i : res := match l with
  | [] => match phQ fuel s X (Z.shiftl gq ge + 2) with Some (tk,X) => Ok tk [] [] X | None => Bad i end
  | C n r cs e lo up::l =>
    let fl := full s n in let x := Z.div2 (r + car s) in let c0 := c2 s n in
    match (if fl then Some cs else halve cs) with None => Bad i | Some hc =>
    let s' := if fl then D else H (Z.odd (r + car s)) in
    let gl := (if fl then 2*lo else 3*Z.div2 lo) + Z.shiftr c0 e in
    if match l with [] => true | C n _ _ _ _ _::_ => 2 <=? gl - nup s' n up end then
      match pass fuel s' gl e l X (i+1) with Bad i => Bad i | Ok tr tc l' X =>
        let tu := match l with [] => Z.shiftr tr e + 1 | C n _ _ _ _ _::_ => nup s' n up end in
        let up' := match l with [] => 0 | C n _ _ _ _ _::_ => ngu s' n e up end in
        let lo' := gl - tu in
        if 2 <=? lo' then
          Ok (if fl then r - car s else x) hc
             (C 5 ((if fl then 2*r else 3*x) + c0 - tr) (upd (if fl then 2 else 3) hc tc) e lo' up'::l') X
        else Bad i end
    else Bad i end end.

Arguments Z.mul : simpl never. Arguments Z.add : simpl never. Arguments Z.sub : simpl never. Arguments Z.pow : simpl never.
Fixpoint seg (ks:list (Z*Z)) X := match ks with [] => X | (n,k)::ks => b (Z.to_nat n) (o::a (Z.to_nat k) (seg ks X)) end.
Fixpoint inv (l:list cell) (ks:list (Z*Z)) (ws:list Z) := match l, ks, ws with
  | [], [], [] => True
  | C n r cs e lo up::l, (n',k)::ks, w::ws => n = n' /\ 1 <= n /\ k = r + dot cs (w::ws) /\ 2 <= k /\ 0 <= e /\ lo * 2^e <= k /\
      match ks with [] => True | (_,k2)::_ => k2 <= up * 2^e end /\ inv l ks ws
  | _, _, _ => False end.

Lemma dot_nil cs : dot cs [] = 0. Proof. destruct cs; reflexivity. Qed.
Lemma dot_opp cs : forall ws, dot (map Z.opp cs) ws = - dot cs ws.
Proof. induction cs; intros [|w ws]; cbn [map dot]; rewrite ?IHcs; lia. Qed.
Lemma dot_psub p : forall q ws, dot (psub p q) ws = dot p ws - dot q ws.
Proof.
  induction p as [|x p IH]; intros q ws; [cbn [psub dot]; rewrite dot_opp; reflexivity|].
  destruct q as [|y q], ws as [|w ws]; cbn [psub dot]; rewrite ?IH; lia.
Qed.
Lemma dot_mul c cs : forall ws, dot (map (Z.mul c) cs) ws = c * dot cs ws.
Proof. induction cs; intros [|w ws]; cbn [map dot]; rewrite ?IHcs; lia. Qed.
Lemma dot_halve cs : forall hc ws, halve cs = Some hc -> dot cs ws = 2 * dot hc ws.
Proof.
  induction cs as [|c cs IH]; cbn [halve]; intros hc ws Q; [injection Q as <-; reflexivity|].
  pose proof (Zdiv2_odd_eqn c) as Ec. destruct (Z.odd c); [discriminate|]. destruct (halve cs) as [l|]; [|discriminate].
  injection Q as <-. destruct ws; cbn [dot]; [lia|]. rewrite (IH l) by reflexivity. lia.
Qed.
Lemma shr_le x e : 0 <= e -> Z.shiftr x e * 2^e <= x < (Z.shiftr x e + 1) * 2^e.
Proof. intro He. rewrite Z.shiftr_div_pow2 by exact He. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) He). pose proof (Z.div_mod x (2^e)). pose proof (Z.mod_pos_bound x (2^e)). nia. Qed.
Lemma tk_nonneg s n k : 2 <= k -> 0 <= tkz s n k.
Proof. intro. unfold tkz, car. destruct (full s n), s as [|[]]; rewrite ?Z.div2_div; lia. Qed.
Lemma nup_ok s n k e up : 0 <= e -> k <= up * 2^e -> tkz s n k <= nup s n up * 2^e.
Proof.
  intros He Hk. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) He) as P. unfold tkz, nup.
  assert (0 <= car s <= 1) by (destruct s as [|[]]; cbn; lia). destruct (full s n); [lia|].
  pose proof (Zdiv2_odd_eqn up). pose proof (Zdiv2_odd_eqn (k + car s)). destruct (Z.odd up), (Z.odd (k + car s)); nia.
Qed.
Lemma ngu_ok s n k e up : 0 <= e -> k <= up * 2^e -> gnz s n k <= ngu s n e up * 2^e.
Proof.
  intros He Hk. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) He) as P. pose proof (nup_ok s n k e up He Hk) as T0. pose proof (shr_le (c2 s n) e He).
  unfold gnz, ngu, tkz, nup in *. destruct (full s n); nia.
Qed.
Lemma gl_ok s n k e lo : 0 <= e -> lo * 2^e <= k -> ((if full s n then 2*lo else 3*Z.div2 lo) + Z.shiftr (c2 s n) e) * 2^e <= gnz s n k.
Proof.
  intros He Hk. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) He) as P. pose proof (shr_le (c2 s n) e He). unfold gnz.
  assert (0 <= car s <= 1) by (destruct s as [|[]]; cbn; lia). destruct (full s n); [nia|].
  enough (Z.div2 lo * 2^e <= Z.div2 (k + car s)) by nia.
  pose proof (Zdiv2_odd_eqn lo). pose proof (Zdiv2_odd_eqn (k + car s)). destruct (Z.odd lo), (Z.odd (k + car s)); nia.
Qed.

Lemma pass_ok fuel X0 : let D0 := de (fun _ => X0) in forall l s gq ge X i ks ws tr tc l' X', 0 <= ge -> inv l ks ws ->
  pass fuel s gq ge l X i = Ok tr tc l' X' ->
  exists ks', inv l' ks' ws /\ map fst ks' = map (fun _ => 5) ks /\
    (match ks, ks' with (n,k)::_, (_,k')::_ => tr + dot tc ws = tkz s n k /\ k' <= gnz s n k | _, _ => tc = [] end) /\
    0 <= tr + dot tc ws /\ PH (gq * 2^ge + 2) s (seg ks (D0 X)) (tr + dot tc ws) (seg ks' (D0 X')).
Proof.
  intro D0. induction l as [|[n r cs e lo up] l IH]; intros s gq ge X i ks ws tr tc l' X' Hge Hi Hp; cbn [pass] in Hp.
  - destruct ks, ws; try contradiction Hi. destruct (phQ _ _ _ _) as [[tk Y]|] eqn:Q; [|discriminate]. injection Hp as <- <- <- <-.
    exists (@nil (Z*Z)). apply (phQ_ok _ _ _ _ _ _ (fun _ => X0)) in Q as [Q0 Q]. rewrite Z.shiftl_mul_pow2 in Q by exact Hge. cbn [dot seg map]. rewrite Z.add_0_r. repeat split; assumption.
  - destruct ks as [|[n' k] ks], ws as [|w ws]; try contradiction Hi. destruct Hi as (<- & Hn & Ek & Hk & He & Hlo & Hup & Hi).
    set (fl := full s n) in *. destruct (if fl then Some cs else halve cs) as [hc|] eqn:Eh; [|discriminate].
    set (s' := if fl then D else H (Z.odd (r + car s))) in *. set (gl := (if fl then _ else _) + Z.shiftr _ _) in *.
    match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    destruct (pass fuel s' gl e l X (i+1)) as [tr1 tc1 l1 X1|] eqn:Ep; [|discriminate].
    match type of Hp with (if 2 <=? gl - ?x then _ else _) = _ => set (tu := x) in *; destruct (Z.leb_spec 2 (gl - tu)) as [H2|]; [|discriminate] end.
    match type of Hp with Ok _ _ (C _ _ _ _ _ ?x::_) _ = _ => set (up' := x) in * end.
    injection Hp as <- <- <- <-.
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ He Hi Ep) as (ks1 & I1 & F1 & T1 & P0 & P1). clear IH Ep.
    set (tk := tr1 + dot tc1 ws) in *.
    assert (EE : s' = nxz s n k /\ (if fl then r - car s else Z.div2 (r + car s)) + dot hc (w::ws) = tkz s n k
       /\ (if fl then 2*r else 3*Z.div2 (r + car s)) + c2 s n + (if fl then 2 else 3) * dot hc (w::ws) = gnz s n k); [|destruct EE as [Es [Et Eg]]].
    { subst s'. unfold nxz, tkz, gnz. fold fl. rewrite Ek. destruct fl.
      - injection Eh as <-. repeat split; ring.
      - rewrite (dot_halve _ _ (w::ws) Eh). set (d := dot hc (w::ws)).
        replace (r + 2*d + car s) with (r + car s + 2*d) by ring. rewrite Z.odd_add_mul_2.
        replace (Z.div2 (r + car s + 2*d)) with (Z.div2 (r + car s) + d) by (rewrite !Z.div2_div; lia). repeat split; ring. }
    pose proof (gl_ok s n k e lo He Hlo) as G. fold fl gl in G.
    pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) He) as P.
    assert (U0 : tk <= tu * 2^e).
    { subst tu tk. destruct l as [|[n2 ? ? ? ? ?] ?], ks as [|[n3 k3] ks3], ws as [|w3 ws3]; try contradiction Hi.
      - destruct ks1 as [|[] ?]; [|discriminate F1]. subst tc1. cbn [dot]. pose proof (shr_le tr1 e He). lia.
      - destruct Hi as (<- & _). destruct ks1 as [|[] ?]; [discriminate F1|]. destruct T1 as [-> _]. apply nup_ok; assumption. }
    assert (K1 : (gl - tu) * 2^e <= gnz s n k - tk) by nia.
    exists ((5,gnz s n k - tk)::ks1). split; [|split; [|split; [|split]]].
    + cbn [inv]. repeat split; try lia; try assumption; try nia.
      * unfold upd. rewrite dot_psub, dot_mul. rewrite <- Eg. cbn [dot]. subst tk. ring.
      * subst up'. destruct l as [|[n2 ? ? ? ? ?] ?], ks as [|[n3 k3] ks3], ws as [|w3 ws3]; try contradiction Hi; destruct ks1 as [|[? k4] ?]; try discriminate F1; [exact Logic.I|].
        destruct Hi as (<- & _). destruct T1 as [_ T1]. pose proof (ngu_ok s' n2 k3 e up He Hup). lia.
    + cbn [map fst]. rewrite F1. reflexivity.
    + split; [exact Et|lia].
    + rewrite Et. apply tk_nonneg; exact Hk.
    + rewrite Et. cbn [seg]. change (Z.to_nat 5) with 5%nat. apply (cell_PH (gl * 2^e + 2)); try assumption; try lia; [|nia]. rewrite <- Es. exact P1.
Qed.

(* High parts: k = (low w bits) + 2^w * shiftr k w. New blocks from old ones, all at once; this is where the time goes. *)
Fixpoint dotk (w:Z) (cs:list Z) (ks:list (Z*Z)) := match cs, ks with c::cs, (_,k)::ks => c * Z.shiftr k w + dotk w cs ks | _, _ => 0 end.
Fixpoint combs (w:Z) (rows:list (Z*list Z)) (ks:list (Z*Z)) : list Z := match rows, ks with
  | (r,cs)::rows, _::ks' => r + dotk w cs ks :: combs w rows ks' | _, _ => [] end.
Fixpoint opn p (mask:Z) (ks:list (Z*Z)) := match ks with [] => [] | (n,k)::ks =>
  let e := Z.max 0 (Z.log2 k - 50) in
  C n (Z.land k mask) p e (Z.shiftr k e) (match ks with [] => 0 | (_,k2)::_ => Z.shiftr k2 e + 1 end) :: opn p mask ks end.
Definition okk (ks:list (Z*Z)) := forallb (fun '(n,k) => andb (1 <=? n) (2 <=? k)) ks.
Definition rows := map (fun '(C _ r cs _ _ _) => (r,cs)).
(* one phase; ks: the blocks when the tile was opened *)
Definition phase fuel w ks m k0 l X : (Z * list cell * list I) + Z :=
  if andb (1 <=? m) (0 <=? k0) then
    let '(q,r) := Z.div_eucl k0 3 in let G := 4*q + m + (if r =? 0 then 0 else 1) - 2 in
    match pass fuel (hs r) G 0 l X 0 with
    | Ok tr tc l' X' => let k := G - (tr + dotk w tc ks) in if 0 <=? k then inl (k,l',X') else inr (-1)
    | Bad i => inr i end
  else inr (-2).
(* up to n phases; i: where it stopped *)
Fixpoint many n fuel w ks m k0 l X cnt : Z*Z*Z * list cell * list I * Z := match n with
  | 0%nat => (cnt,m,k0,l,X,-3)
  | Datatypes.S n => match phase fuel w ks m k0 l X with
    | inl (k0',l',X') => many n fuel w ks 2 k0' l' X' (cnt+1)
    | inr i => (cnt,m,k0,l,X,i) end end.
Definition st := (Z * Z * list (Z*Z) * list I)%type.
Definition den X0 (s:st) : Cf := let '(m,k0,ks,X) := s in (Bm,a (Z.to_nat k0) (seg ks (de (fun _ => X0) X)),o::o::u (Z.to_nat m) []).
Definition tile n fuel (s:st) : Z * st * Z := let '(m,k0,ks,X) := s in
  let w := Z.of_nat n in
  if okk ks then let '(cnt,m',k0',l',X',i) := many n fuel w ks m k0 (opn [2^w] (Z.ones w) ks) X 0 in
    if cnt =? 0 then (0,s,i) else (cnt,(m',k0',map (pair 5) (combs w (rows l') ks),X'),i)
  else (0,s,-4).

Definition his w := map (fun nk : Z*Z => Z.shiftr (snd nk) w).
Lemma dotk_ok w cs : forall ks, dotk w cs ks = dot cs (his w ks).
Proof. induction cs; intros [|[n k] ks]; cbn [dotk dot his map snd]; rewrite ?IHcs; reflexivity. Qed.
Lemma opn_ok w ks : 0 <= w -> okk ks = true -> inv (opn [2^w] (Z.ones w) ks) ks (his w ks).
Proof.
  intro Hw. induction ks as [|[n k] ks IH]; [reflexivity|]. cbn [okk forallb]. intro C0. apply andb_prop in C0 as [C1 C2]. apply andb_prop in C1 as [C1 C3].
  cbn [opn his map snd inv]. set (e := Z.max 0 (Z.log2 k - 50)). assert (He : 0 <= e) by lia.
  repeat split; try lia.
  - cbn [dot]. rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. pose proof (Z.div_mod k (2^w) ltac:(pose proof (Z.pow_pos_nonneg 2 w); lia)). rewrite dot_nil || idtac. lia.
  - apply shr_le; exact He.
  - destruct ks as [|[n2 k2] ks]; [exact Logic.I|]. pose proof (shr_le k2 e He). lia.
  - apply IH; exact C2.
Qed.
Lemma combs_ok w ks : forall l ks', inv l ks' (his w ks) -> combs w (rows l) ks = map snd ks'.
Proof.
  induction ks as [|[n k] ks IH]; intros l ks' Hi; destruct l as [|[n1 r cs e lo up] l], ks' as [|[n2 k2] ks']; try contradiction Hi; [reflexivity|].
  cbn [his map snd inv] in Hi. destruct Hi as (_ & _ & Ek & _ & _ & _ & _ & Hi). cbn [rows map combs snd]. f_equal.
  - rewrite dotk_ok. cbn [his map snd]. symmetry. exact Ek.
  - apply IH. exact Hi.
Qed.
Lemma phase_ok X0 fuel w ks m k0 l X k0' l' X' ks1 : inv l ks1 (his w ks) -> phase fuel w ks m k0 l X = inl (k0',l',X') ->
  exists ks2, inv l' ks2 (his w ks) /\ map fst ks2 = map (fun _ => 5) ks1 /\ To (den X0 (m,k0,ks1,X)) (den X0 (2,k0',ks2,X')).
Proof.
  intros Hi. unfold phase. destruct (Z.leb_spec 1 m), (Z.leb_spec 0 k0); cbn [andb]; try discriminate.
  pose proof (Z.div_eucl_eq k0 3 ltac:(lia)) as Q0. pose proof (Z.mod_pos_bound k0 3 ltac:(lia)) as Q1. unfold Z.modulo in Q1.
  destruct (Z.div_eucl k0 3) as [q r]. cbv beta iota zeta in Q0, Q1 |- *. destruct (pass _ _ _ _ _ _ _) as [tr tc l1 X1|] eqn:Ep; [|discriminate].
  rewrite dotk_ok. match goal with |- context [0 <=? ?x] => destruct (Z.leb_spec 0 x) as [L|]; [|discriminate] end. intro Q; injection Q as <- <- <-.
  destruct (pass_ok fuel X0 _ _ _ _ _ _ _ _ _ _ _ _ (Z.le_refl 0) Hi Ep) as (ks2 & I2 & F2 & _ & P0 & P1). exists ks2. split; [exact I2|split; [exact F2|]].
  assert (q = k0/3 /\ r = k0 mod 3) as [Eq Er] by lia. rewrite Eq, Er in *. unfold den. change (Z.to_nat 2) with 2%nat.
  match goal with |- To _ (_,a (Z.to_nat ?x) _,_) => match type of P1 with PH _ _ _ ?tk _ => replace x with (4*(k0/3) + m + (if k0 mod 3 =? 0 then 0 else 1) - tk - 2) by lia end end.
  eapply head_PH; [lia|lia|lia|exact P1|..]; lia.
Qed.
Lemma many_ok X0 n fuel w ks : forall m k0 l X cnt ks1 cnt' m' k0' l' X' i, 0 <= cnt -> inv l ks1 (his w ks) ->
  many n fuel w ks m k0 l X cnt = (cnt',m',k0',l',X',i) ->
  exists ks2, inv l' ks2 (his w ks) /\ cnt <= cnt' /\ (cnt' = cnt /\ ks2 = ks1 \/ map fst ks2 = map (fun _ => 5) ks1) /\ To (den X0 (m,k0,ks1,X)) (den X0 (m',k0',ks2,X')).
Proof.
  induction n as [|n IH]; intros m k0 l X cnt ks1 cnt' m' k0' l' X' i Hc Hi; cbn [many].
  { intro Q; injection Q as <- <- <- <- <- <-. exists ks1. split; [exact Hi|split; [lia|split; [left; split; reflexivity|apply To_refl]]]. }
  destruct (phase _ _ _ _ _ _ _) as [[[k1 l1] X1]|j] eqn:Ep.
  - intro Q. destruct (phase_ok X0 _ _ _ _ _ _ _ _ _ _ _ Hi Ep) as (ks2 & I2 & F2 & T2).
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ (Z.le_le_succ_r _ _ Hc : 0 <= cnt+1) I2 Q) as (ks3 & I3 & C3 & F3 & T3).
    exists ks3. split; [exact I3|split; [lia|split; [right|eapply To_trans; eassumption]]].
    destruct F3 as [[_ ->]|F3]; [exact F2|]. rewrite F3. clear -F2. revert ks1 F2. induction ks2 as [|? ? IH]; intros [|? ?] F2; try discriminate F2; [reflexivity|]. cbn [map] in *. injection F2 as _ F2. f_equal. apply IH; exact F2.
  - intro Q; injection Q as <- <- <- <- <- <-. exists ks1. split; [exact Hi|split; [lia|split; [left; split; reflexivity|apply To_refl]]].
Qed.
Lemma fives (ks ks':list (Z*Z)) : map fst ks = map (fun _ => 5) ks' -> map (pair 5) (map snd ks) = ks.
Proof. revert ks'. induction ks as [|[n k] ks IH]; intros [|? ks'] Q; try discriminate Q; [reflexivity|]. cbn [map fst snd] in *. injection Q as -> Q. f_equal. eapply IH; exact Q. Qed.
Lemma tile_ok X0 n fuel s cnt s' i : tile n fuel s = (cnt,s',i) -> To (den X0 s) (den X0 s').
Proof.
  destruct s as [[[m k0] ks] X]. unfold tile. destruct (okk ks) eqn:O0; [|intro Q; injection Q as <- <- <-; apply To_refl].
  destruct (many _ _ _ _ _ _ _ _ _) as [[[[[c m'] k0'] l'] X'] j] eqn:M.
  destruct (many_ok X0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Z.le_refl 0) (opn_ok _ _ (Nat2Z.is_nonneg n) O0) M) as (ks2 & I2 & C2 & F2 & T2).
  destruct (Z.eqb_spec c 0); intro Q; injection Q as <- <- <-; [apply To_refl|].
  destruct F2 as [[F2 _]|F2]; [contradiction|]. rewrite (combs_ok _ _ _ _ I2), (fives _ _ F2). exact T2.
Qed.

(* A phase that stops at the i-th block: blocks i and i+1 as an end of the list, with what follows not looked at. *)
Definition its (ks:list (Z*Z)) X := fold_right (fun '(n,k) l => B (Z.to_N n)::K o::A (Z.to_N k)::l) X ks.
Fixpoint promo lim (X:list I) : list (Z*Z) * list I := match X with
  | B n::K o::A k::Y => if lim <=? Z.log2 (Z.of_N k) then let '(p,q) := promo lim Y in ((Z.of_N n,Z.of_N k)::p,q) else ([],X)
  | _ => ([],X) end.
Definition event fuel (s:st) i : option st := let '(m,k0,ks,X) := s in
  let i := Z.to_nat (Z.min i (Z.of_nat (length ks) - 1)) in
  let go P X := if okk P then match phase fuel 1 P m k0 (opn [2] 1 P) X with
    | inl (k0',l',X') => Some (k0',map (pair 5) (combs 1 (rows l') P),X') | inr _ => None end else None in
  let P := firstn i ks in match skipn i ks with
  | p1::p2::(_::_) as rest => match go P (its [p1;p2] [E false]) with
    | Some (k0',P',X') => match promo 1 X' with (p,[E false]) => Some (2,k0',P'++p++rest,X) | _ => None end
    | None => None end
  | r => match go P (its r X) with Some (k0',P',X') => Some (2,k0',P',X') | None => None end end.
Lemma its_ok rho ks X : de rho (its ks X) = seg ks (de rho X).
Proof. induction ks as [|[n k] ks IH]; [reflexivity|]. cbn [its fold_right de seg] in *. rewrite !Z_N_nat. do 3 f_equal. exact IH. Qed.
Lemma promo_ok lim rho : forall X p q, promo lim X = (p,q) -> de rho X = seg p (de rho q).
Proof.
  fix IH 1. intros X p q. destruct X as [|[|?|n|?|?] X]; cbn [promo]; try (intro Q; injection Q as <- <-; reflexivity).
  destruct X as [|[[]|?|?|?|?] X]; try (intro Q; injection Q as <- <-; reflexivity).
  destruct X as [|[|k|?|?|?] X]; try (intro Q; injection Q as <- <-; reflexivity).
  destruct (lim <=? _); [|intro Q; injection Q as <- <-; reflexivity]. destruct (promo lim X) as [p1 q1] eqn:R. intro Q; injection Q as <- <-.
  cbn [de seg]. rewrite (IH _ _ _ R). rewrite !Z_N_nat || idtac. replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) by lia. replace (Z.to_nat (Z.of_N k)) with (N.to_nat k) by lia. reflexivity.
Qed.
Lemma seg_app p q X : seg (p++q) X = seg p (seg q X).
Proof. induction p as [|[n k] p IH]; [reflexivity|]. cbn [app seg]. rewrite IH. reflexivity. Qed.
Lemma go_ok X0 fuel m k0 P X k0' l' X' : okk P = true -> phase fuel 1 P m k0 (opn [2] 1 P) X = inl (k0',l',X') ->
  To (den X0 (m,k0,P,X)) (den X0 (2,k0',map (pair 5) (combs 1 (rows l') P),X')).
Proof.
  intros O0 Ep. destruct (phase_ok X0 _ _ _ _ _ _ _ _ _ _ _ (opn_ok 1 P ltac:(lia) O0) Ep) as (ks2 & I2 & F2 & T2).
  rewrite (combs_ok _ _ _ _ I2), (fives _ _ F2). exact T2.
Qed.
Lemma event_ok X0 fuel s i s' : event fuel s i = Some s' -> To (den X0 s) (den X0 s').
Proof.
  destruct s as [[[m k0] ks] X]. unfold event. set (i' := Z.to_nat _). set (P := firstn i' ks).
  assert (Ek : ks = P ++ skipn i' ks) by (symmetry; apply firstn_skipn). destruct (okk P) eqn:O0.
  2: { destruct (skipn i' ks) as [|? [|? [|? ?]]]; discriminate. }
  assert (R1 : forall r, skipn i' ks = r -> match (match phase fuel 1 P m k0 (opn [2] 1 P) (its r X) with inl (k0',l',X') => Some (k0',map (pair 5) (combs 1 (rows l') P),X') | inr _ => None end) with
    Some (k0',P',X') => Some (2,k0',P',X') | None => None end = Some s' -> To (den X0 (m,k0,ks,X)) (den X0 s')).
  { intros r Er. destruct (phase _ _ _ _ _ _ _) as [[[k1 l1] X1]|] eqn:Ep; [|discriminate]. intro Q; injection Q as <-.
    apply (go_ok X0) in Ep; [|exact O0]. unfold den in *. rewrite its_ok, <- seg_app, <- Er, <- Ek in Ep. exact Ep. }
  destruct (skipn i' ks) as [|p1 [|p2 [|p3 rest]]] eqn:Er; try (apply R1; reflexivity). clear R1.
  destruct (phase _ _ _ _ _ _ _) as [[[k1 l1] X1]|] eqn:Ep; [|discriminate].
  destruct (promo 1 X1) as [p q] eqn:Pr. destruct q as [|[| | | |[]] [|? ?]]; try discriminate. intro Q; injection Q as <-.
  apply (go_ok (seg (p3::rest) (de (fun _ => X0) X))) in Ep; [|exact O0]. unfold den in *. rewrite its_ok, (promo_ok _ _ _ _ _ Pr) in Ep. cbn [de] in Ep.
  rewrite <- !seg_app, <- !app_assoc in Ep. cbn [app] in Ep. rewrite <- Ek in Ep. exact Ep.
Qed.

(* The first block runs out inside a phase: the next one becomes the first, with another counter. *)
Fixpoint goH fuel (c:Ci) : option (Z*Z) := match fuel with 0%nat => None | Datatypes.S fuel => match next c with
  | Go (Bm,[A k;E false],[K o;K o;U m]) => Some (Z.of_N m,Z.of_N k)
  | Go c => goH fuel c | _ => None end end.
Definition headout (s:st) : option st := match s with (m,k0,(n,k)::ks,X) =>
    match goH 5 (Bm,[A (Z.to_N k0);B (Z.to_N n);K o;A (Z.to_N k);E false],[K o;K o;U (Z.to_N m)]) with Some (m',k') => Some (m',k',ks,X) | None => None end
  | _ => None end.
Lemma goH_ok rho fuel : forall c m k, goH fuel c = Some (m,k) -> To (dec rho c) (Bm,a (Z.to_nat k) (rho false),o::o::u (Z.to_nat m) []).
Proof.
  induction fuel as [|fuel IH]; intros c m k; [discriminate|]. cbn [goH]. pose proof (next_ok rho c) as G. destruct (next c) as [d| |]; try discriminate.
  intro Q. eapply To_trans; [exact G|]. clear G.
  destruct d as [[[] l] r]; try (apply IH; exact Q).
  destruct l as [|[|k'|?|?|?] [|[| | | |[]] [|? ?]]]; try (apply IH; exact Q).
  destruct r as [|[[]|?|?|?|?] [|[[]|?|?|?|?] [|[| | |m'|] [|? ?]]]]; try (apply IH; exact Q).
  injection Q as <- <-. cbn [dec de]. replace (Z.to_nat (Z.of_N k')) with (N.to_nat k') by lia. replace (Z.to_nat (Z.of_N m')) with (N.to_nat m') by lia. apply To_refl.
Qed.
Lemma headout_ok X0 s s' : headout s = Some s' -> To (den X0 s) (den X0 s').
Proof.
  destruct s as [[[m k0] [|[n k] ks]] X]; [discriminate|]. unfold headout. destruct (goH _ _) as [[m' k']|] eqn:G; [|discriminate]. intro Q; injection Q as <-.
  apply (goH_ok (fun _ => seg ks (de (fun _ => X0) X))) in G. cbn [dec de] in G. rewrite !Z_N_nat in G. exact G.
Qed.

(* A phase by single steps of the program, on the whole list; and one round. *)
Inductive out3 := Cont (s:st) (cnt:Z) | HALT | STUCK.
Fixpoint goP fuel (c:Ci) : out3 := match fuel with 0%nat => STUCK | Datatypes.S fuel => match next c with
  | Go (Bm,A k::X,[K o;K o;U 2%N]) => Cont (2,Z.of_N k,[],X) 1
  | Go c => goP fuel c | Run_1RB1RF_1LC0LA.Halt => HALT | Run_1RB1RF_1LC0LA.Stuck => STUCK end end.
Definition plain fuel (s:st) := let '(m,k0,ks,X) := s in goP fuel (Bm,A (Z.to_N k0)::its ks X,[K o;K o;U (Z.to_N m)]).
Definition enter lim (s:st) : st := let '(m,k0,ks,X) := s in let '(p,q) := promo lim X in (m,k0,ks++p,q).
Definition round n fuel pf lim (s:st) : out3 := let s := enter lim s in
  let '(cnt,s',i) := tile n fuel s in if 0 <? cnt then Cont s' cnt else
  match (if i =? -1 then None else event fuel s i) with Some s' => Cont s' 1 | None =>
  match headout s with Some s' => Cont s' 0 | None => plain pf s end end.
Definition D0 (s:st) := den [] s.
Lemma goP_ok fuel : forall c, match goP fuel c with Cont s _ => To (dec (fun _ => []) c) (D0 s) | HALT => halts tm (sem (dec (fun _ => []) c)) | STUCK => True end.
Proof.
  induction fuel as [|fuel IH]; intros c; [exact Logic.I|]. cbn [goP]. pose proof (next_ok (fun _ => []) c) as G. destruct (next c) as [d| |]; [|exact G|exact Logic.I].
  assert (J : match goP fuel d with Cont s _ => To (dec (fun _ => []) c) (D0 s) | HALT => halts tm (sem (dec (fun _ => []) c)) | STUCK => True end).
  { specialize (IH d). destruct (goP fuel d); [eapply To_trans; eassumption|eapply halts_evstep; eassumption|exact Logic.I]. }
  destruct d as [[[] l] r]; try exact J. destruct l as [|[|k|?|?|?] X]; try exact J.
  destruct r as [|[[]|?|?|?|?] [|[[]|?|?|?|?] [|[| | |[|[?|[?|?|]|]]|] [|? ?]]]]; try exact J.
  cbn [dec de] in G. unfold D0, den. cbn [seg]. replace (Z.to_nat (Z.of_N k)) with (N.to_nat k) by lia. exact G.
Qed.
Lemma enter_ok lim s : D0 (enter lim s) = D0 s.
Proof. destruct s as [[[m k0] ks] X]. unfold enter. destruct (promo lim X) as [p q] eqn:Q. unfold D0, den. rewrite seg_app, <- (promo_ok _ _ _ _ _ Q). reflexivity. Qed.
Theorem round_ok n fuel pf lim s : match round n fuel pf lim s with Cont s' _ => To (D0 s) (D0 s') | HALT => halts tm (sem (D0 s)) | STUCK => True end.
Proof.
  unfold round. rewrite <- (enter_ok lim s). set (s0 := enter lim s). clearbody s0. destruct (tile n fuel s0) as [[cnt s'] i] eqn:Et.
  destruct (0 <? cnt); [exact (tile_ok _ _ _ _ _ _ _ Et)|].
  destruct (if i =? -1 then None else event fuel s0 i) as [s1|] eqn:Ee. { destruct (i =? -1); [discriminate|]. exact (event_ok _ _ _ _ _ Ee). }
  destruct (headout s0) as [s1|] eqn:Eh; [exact (headout_ok _ _ _ Eh)|]. clear.
  destruct s0 as [[[m k0] ks] X]. unfold plain. pose proof (goP_ok pf (Bm,A (Z.to_N k0)::its ks X,[K o;K o;U (Z.to_N m)])) as G.
  cbn [dec de] in G. rewrite !Z_N_nat, its_ok in G. exact G.
Qed.
(* j rounds, j in binary, from blank tape *)
Definition cont fn x := match x with Cont s c => match fn s with Cont s d => Cont s (c+d) | y => y end | y => y end.
Fixpoint rounds j n fuel pf lim (s:st) : out3 := match j with
  | xH => round n fuel pf lim s | xO j => cont (rounds j n fuel pf lim) (rounds j n fuel pf lim s)
  | xI j => cont (rounds j n fuel pf lim) (cont (rounds j n fuel pf lim) (round n fuel pf lim s)) end.
Lemma cont_ok c0 fn x : (forall s, match fn s with Cont s' _ => To (D0 s) (D0 s') | HALT => halts tm (sem (D0 s)) | STUCK => True end) ->
  match x with Cont s' _ => To c0 (D0 s') | HALT => halts tm (sem c0) | STUCK => True end ->
  match cont fn x with Cont s' _ => To c0 (D0 s') | HALT => halts tm (sem c0) | STUCK => True end.
Proof.
  intros Hf. destruct x as [s c| |]; [|exact (fun G => G)..]. intro G. cbn [cont]. specialize (Hf s). destruct (fn s) as [s' d| |]; [eapply To_trans; eassumption|eapply halts_evstep; eassumption|exact Logic.I].
Qed.
Theorem rounds_ok j n fuel pf lim : forall s, match rounds j n fuel pf lim s with Cont s' _ => To (D0 s) (D0 s') | HALT => halts tm (sem (D0 s)) | STUCK => True end.
Proof. induction j; intro s; cbn [rounds]; [apply cont_ok; [assumption|]; apply cont_ok; [assumption|]; apply round_ok|apply cont_ok; [assumption|apply IHj]|apply round_ok]. Qed.
Theorem halts_of_rounds f0 j n fuel pf lim s c : goP f0 init = Cont s c -> rounds j n fuel pf lim s = HALT -> halts tm c0.
Proof.
  intros G Q. pose proof (goP_ok f0 init) as G1. rewrite G in G1. pose proof (rounds_ok j n fuel pf lim s) as R1. rewrite Q in R1.
  eapply halts_evstep; [|apply (start (fun _ => []))]. eapply halts_evstep; [exact R1|exact G1].
Qed.

(* a small run inside Coq: 128 rounds, without a halt *)
Example rounds_small : match goP 1000 init with Cont s _ => match rounds 128 24 5000 20000 600 s with Cont _ c => 500 <? c | _ => false end | _ => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Print Assumptions halts_of_rounds.
