(** * The generalized Chinese remainder theorem

    A finite system of congruences [x ≡ a i (mod b i)], [i ∈ S], with arbitrary
    positive moduli has a solution iff every two of them are compatible:
    [a i ≡ a j (mod gcd (b i) (b j))].

    The proof merges two congruences at a time with Bézout's identity
    ([egcdnP]), using that gcd distributes over lcm. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Modular-arithmetic helpers *)

Lemma eqmod_dvd (d m x y : nat) : d %| m -> x = y %[mod m] -> x = y %[mod d].
Proof. by move=> dm exy; rewrite -(modn_dvdm x dm) exy modn_dvdm. Qed.

Lemma eqn_mod_lcm (m n x y : nat) :
  (x == y %[mod lcmn m n]) = (x == y %[mod m]) && (x == y %[mod n]).
Proof.
wlog le : x y / y <= x.
  move=> hw; have [le|/ltnW le] := leqP y x; first exact: hw.
  by rewrite [x == y %[mod lcmn m n]]eq_sym [x == y %[mod m]]eq_sym
             [x == y %[mod n]]eq_sym; apply: hw.
by rewrite (eqn_mod_dvd (lcmn m n) le) (eqn_mod_dvd m le) (eqn_mod_dvd n le) dvdn_lcm.
Qed.

Lemma eqn_mod_biglcm (I : eqType) (s : seq I) (f : I -> nat) (x y : nat) :
  (x == y %[mod \big[lcmn/1]_(i <- s) f i]) = all (fun i => x == y %[mod f i]) s.
Proof.
elim: s => [|i s IH]; first by rewrite big_nil !modn1 eqxx.
by rewrite big_cons eqn_mod_lcm IH.
Qed.

Lemma biglcm_gt0 (I : eqType) (s : seq I) (f : I -> nat) :
  (forall i, 0 < f i) -> 0 < \big[lcmn/1]_(i <- s) f i.
Proof.
move=> f0; elim: s => [|i s IH]; first by rewrite big_nil.
by rewrite big_cons lcmn_gt0 f0 IH.
Qed.

Lemma dvd_biglcm (I : eqType) (s : seq I) (f : I -> nat) k :
  k \in s -> f k %| \big[lcmn/1]_(i <- s) f i.
Proof.
elim: s => // i s IH; rewrite inE big_cons => /orP[/eqP->|/IH H].
- exact: dvdn_lcml.
- exact: dvdn_trans H (dvdn_lcmr _ _).
Qed.

(** gcd distributes over lcm, for positive numbers. *)
Lemma gcdn_lcmDl_pos (m n p : nat) : 0 < m -> 0 < n -> 0 < p ->
  gcdn (lcmn m n) p = lcmn (gcdn m p) (gcdn n p).
Proof.
move=> m0 n0 p0; apply: eqn_from_log; rewrite ?(gcdn_gt0, lcmn_gt0) ?m0 ?n0 ?p0 //=.
by move=> q; rewrite !(logn_gcd, logn_lcm) ?(gcdn_gt0, lcmn_gt0) ?m0 ?n0 ?p0 // minn_maxl.
Qed.

Lemma gcdn_biglcm (I : eqType) (s : seq I) (f : I -> nat) (c : nat) :
  0 < c -> (forall i, 0 < f i) ->
  gcdn (\big[lcmn/1]_(i <- s) f i) c = \big[lcmn/1]_(i <- s) gcdn (f i) c.
Proof.
move=> c0 f0; elim: s => [|i s IH]; first by rewrite !big_nil gcd1n.
by rewrite !big_cons gcdn_lcmDl_pos ?f0 ?biglcm_gt0 // IH.
Qed.

(** ** Merging two congruences with arbitrary moduli *)
Lemma crt_merge (M d r s : nat) : 0 < M -> 0 < d ->
  r == s %[mod gcdn M d] ->
  exists y, (y == r %[mod M]) && (y == s %[mod d]).
Proof.
move=> M0 d0.
wlog le_rs : M d r s M0 d0 / r <= s.
  move=> hw Hc; have [le|/ltnW le] := leqP r s; first exact: (hw M d r s M0 d0 le Hc).
  have Hc' : s == r %[mod gcdn d M] by rewrite gcdnC eq_sym.
  have [y /andP[yd yM]] := hw d M s r d0 M0 le Hc'.
  by exists y; rewrite yM yd.
move=> Hc.
have gdvd : gcdn M d %| (s - r) by rewrite -(eqn_mod_dvd (gcdn M d) le_rs) eq_sym.
set q := (s - r) %/ gcdn M d.
have gq : gcdn M d * q = s - r by rewrite mulnC (divnK gdvd).
case: (@egcdnP M d M0) => km kn def_eq _.   (* km * M = kn * d + gcdn M d *)
exists (r + M * km * q); apply/andP; split; apply/eqP.
- have -> : r + M * km * q = (km * q) * M + r by nia.
  exact: modnMDl.
- have hr : r + (s - r) = s by rewrite subnKC.
  have -> : r + M * km * q = (kn * q) * d + s by move: def_eq gq hr; nia.
  exact: modnMDl.
Qed.

(** ** Pairwise compatible implies simultaneously solvable, over a list *)
Lemma crt_seq (I : eqType) (a b : I -> nat) (s : seq I) :
  (forall i, 0 < b i) ->
  {in s &, forall i j, a i == a j %[mod gcdn (b i) (b j)]} ->
  exists x, forall i, i \in s -> x == a i %[mod b i].
Proof.
move=> b0; elim: s => [|i0 s IH] compat; first by exists 0 => i; rewrite in_nil.
have compat' : {in s &, forall j k, a j == a k %[mod gcdn (b j) (b k)]}.
  by move=> j k js ks; apply: compat; rewrite inE ?js ?ks orbT.
have [x' Hx'] := IH compat'.
have key : x' == a i0 %[mod gcdn (\big[lcmn/1]_(j <- s) b j) (b i0)].
  rewrite (@gcdn_biglcm _ s b (b i0) (b0 i0) b0) eqn_mod_biglcm.
  apply/allP => j js.
  have e1 : x' = a j %[mod gcdn (b j) (b i0)].
    by apply: (eqmod_dvd (dvdn_gcdl _ _)); apply/eqP; exact: (Hx' j js).
  have e2 : a j = a i0 %[mod gcdn (b j) (b i0)].
    by apply/eqP; apply: compat; rewrite inE ?js ?eqxx ?orbT.
  by apply/eqP; rewrite e1 e2.
have [y /andP[yL ys]] := crt_merge (@biglcm_gt0 _ s b b0) (b0 i0) key.
exists y => k; rewrite inE => /orP[/eqP->|ks]; first by rewrite ys.
have dk := @dvd_biglcm _ s b k ks.
have -> : y = x' %[mod b k] by apply: (eqmod_dvd dk); apply/eqP.
exact: Hx'.
Qed.

(** ** Over a finite set: the hypothesis [gen_crt] of [partitioned_scp.v] *)
Theorem gen_crt_general (n : nat) (a b : 'I_n -> nat) (S : {set 'I_n}) :
  (forall i, 0 < b i) ->
  (exists x : nat, forall i, i \in S -> x == a i %[mod b i])
  <-> {in S &, forall i j, a i == a j %[mod gcdn (b i) (b j)]}.
Proof.
move=> b0; split=> [[x Hx] i j iS jS | Hpw].
- have exi : x = a i %[mod gcdn (b i) (b j)].
    by apply: (eqmod_dvd (dvdn_gcdl _ _)); apply/eqP; exact: (Hx i iS).
  have exj : x = a j %[mod gcdn (b i) (b j)].
    by apply: (eqmod_dvd (dvdn_gcdr _ _)); apply/eqP; exact: (Hx j jS).
  by apply/eqP; rewrite -exi exj.
- have HS : {in enum S &, forall i j, a i == a j %[mod gcdn (b i) (b j)]}.
    by move=> i j; rewrite !mem_enum => iS jS; apply: Hpw.
  have [x Hx] := @crt_seq _ a b (enum S) b0 HS.
  by exists x => i iS; apply: Hx; rewrite mem_enum.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check gen_crt_general.
Print Assumptions gen_crt_general.
