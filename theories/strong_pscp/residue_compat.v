(** * Congruences from a pool of distinct primes

    PAPER: Lemma 14 (compatibility over a prime pool, [compat_iff_shared_eq]).

    Each vertex of the construction is one congruence [(a, b)], where [b] is a
    product of distinct primes from a common pool and [a] is the CRT combination
    of prescribed residues. Two congruences are compatible,

        a1 = a2  (mod gcd b1 b2),

    iff the two vertices agree on every prime they share. This file proves that
    equivalence for squarefree moduli. It uses the identity

        gcd (∏_{p ∈ P1} p) (∏_{p ∈ P2} p) = lcm_{p ∈ P1} (if p ∈ P2 then p else 1)

    and [pscp_crt.eqn_mod_biglcm], which splits a congruence modulo an lcm. The
    CRT combination exists by [pscp_crt.crt_seq]. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.transformation Require Import pscp_crt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 A vertex: a list of (residue, prime) pairs with distinct primes *)

Definition prs (l : seq (nat * nat)) : seq nat := map snd l.

(** Well-formed: every modulus is prime, and no prime repeats. *)
Definition pool_wf (l : seq (nat * nat)) : bool := all prime (prs l) && uniq (prs l).

(** The modulus: the product of the primes. *)
Definition pmod (l : seq (nat * nat)) : nat := \prod_(i <- prs l) i.

(** [a] realises [l] when it satisfies every prescribed congruence. *)
Definition realizes (l : seq (nat * nat)) (a : nat) : Prop :=
  forall x, x \in l -> a = x.1 %[mod x.2].

(** ** §2 Arithmetic over a list of distinct primes *)

Lemma prime_dvd_prod (p : nat) (ps : seq nat) :
  prime p -> all prime ps -> (p %| \prod_(i <- ps) i) = (p \in ps).
Proof.
move=> pp; elim: ps => [|q ps IH].
- move=> _; rewrite big_nil dvdn1 in_nil.
  by apply/negbTE; rewrite neq_ltn (prime_gt1 pp) orbT.
- move=> /= /andP[pq allp]; rewrite big_cons Euclid_dvdM // IH // inE.
  by rewrite (dvdn_prime2 pp pq).
Qed.

Lemma biglcm_gt0_seq (s : seq nat) :
  all (fun i => 0 < i) s -> 0 < \big[lcmn/1]_(i <- s) i.
Proof.
elim: s => [|i s IH]; first by rewrite big_nil.
by move=> /andP[i0 s0]; rewrite big_cons lcmn_gt0 i0 IH.
Qed.

Lemma eq_biglcm_seq (s : seq nat) (f g : nat -> nat) :
  {in s, f =1 g} -> \big[lcmn/1]_(i <- s) f i = \big[lcmn/1]_(i <- s) g i.
Proof.
elim: s => [|i s IH] H; first by rewrite !big_nil.
rewrite !big_cons H ?mem_head // IH // => j js.
by apply: H; rewrite inE js orbT.
Qed.

Lemma gcdn_biglcm_seq (s : seq nat) (c : nat) :
  0 < c -> all (fun i => 0 < i) s ->
  gcdn (\big[lcmn/1]_(i <- s) i) c = \big[lcmn/1]_(i <- s) gcdn i c.
Proof.
move=> c0; elim: s => [|i s IH]; first by rewrite !big_nil gcd1n.
move=> /andP[i0 s0]; rewrite !big_cons.
by rewrite gcdn_lcmDl_pos ?i0 ?c0 ?biglcm_gt0_seq // IH.
Qed.

(** The product of distinct primes is their lcm. *)
Lemma prod_eq_biglcm (ps : seq nat) :
  all prime ps -> uniq ps -> \prod_(i <- ps) i = \big[lcmn/1]_(i <- ps) i.
Proof.
elim: ps => [|p ps IH]; first by rewrite big_nil big_nil.
move=> /andP[pp allp] /andP[pNs ups]; rewrite big_cons big_cons -IH //.
have cop : coprime p (\prod_(i <- ps) i).
  by rewrite prime_coprime // prime_dvd_prod.
have := muln_lcm_gcd p (\prod_(i <- ps) i).
by rewrite /coprime in cop; rewrite (eqP cop) muln1 => ->.
Qed.

Lemma gcdn_prime_prod (p : nat) (ps : seq nat) :
  prime p -> all prime ps ->
  gcdn p (\prod_(i <- ps) i) = (if p \in ps then p else 1).
Proof.
move=> pp allp; case: ifPn => [pin|pout].
- by apply/gcdn_idPl; rewrite prime_dvd_prod.
- by apply/eqP; rewrite -/(coprime _ _) prime_coprime // prime_dvd_prod.
Qed.

(** ** §3 The gcd of two squarefree moduli is the lcm of the shared primes *)

Lemma gcdn_pmod (l1 l2 : seq (nat * nat)) :
  pool_wf l1 -> pool_wf l2 ->
  gcdn (pmod l1) (pmod l2)
  = \big[lcmn/1]_(i <- prs l1) (if i \in prs l2 then i else 1).
Proof.
move=> /andP[p1 u1] /andP[p2 u2]; rewrite /pmod.
have pos1 : all (fun i => 0 < i) (prs l1).
  by apply/allP=> i /(allP p1) /prime_gt0.
have pos2 : 0 < \prod_(i <- prs l2) i.
  rewrite big_seq_cond; apply: prodn_cond_gt0 => i /andP[/(allP p2) pi _].
  exact: prime_gt0.
rewrite (prod_eq_biglcm p1 u1) (gcdn_biglcm_seq pos2 pos1).
apply: eq_biglcm_seq => i /(allP p1) pi.
exact: gcdn_prime_prod.
Qed.

(** ** §4 The characterisation of compatibility *)

(** Compatibility is agreement modulo every shared prime. *)
Theorem compat_shared_primesP (l1 l2 : seq (nat * nat)) (a1 a2 : nat) :
  pool_wf l1 -> pool_wf l2 ->
  (a1 == a2 %[mod gcdn (pmod l1) (pmod l2)])
  = all (fun i => (i \in prs l2) ==> (a1 == a2 %[mod i])) (prs l1).
Proof.
move=> w1 w2; rewrite (gcdn_pmod w1 w2) eqn_mod_biglcm.
apply: eq_in_all => i _; case: ifPn => _ //=.
by rewrite !modn1 eqxx.
Qed.

(** Two vertices are compatible iff, on every prime carried by both, the prescribed
    residues agree modulo that prime. *)
Theorem compat_iff_shared (l1 l2 : seq (nat * nat)) (a1 a2 : nat) :
  pool_wf l1 -> pool_wf l2 -> realizes l1 a1 -> realizes l2 a2 ->
  (a1 = a2 %[mod gcdn (pmod l1) (pmod l2)]
   <-> forall x y, x \in l1 -> y \in l2 -> x.2 = y.2 -> x.1 = y.1 %[mod x.2]).
Proof.
move=> w1 w2 r1 r2; split=> [/eqP H x y xl1 yl2 exy|H].
- have i2 : x.2 \in prs l2 by rewrite exy /prs; apply/mapP; exists y.
  have i1 : x.2 \in prs l1 by rewrite /prs; apply/mapP; exists x.
  move: H; rewrite (@compat_shared_primesP l1 l2 a1 a2 w1 w2) => /allP /(_ _ i1).
  rewrite i2 /= => /eqP Ha.
  by rewrite -(r1 x xl1) Ha exy (r2 y yl2).
- apply/eqP; rewrite (@compat_shared_primesP l1 l2 a1 a2 w1 w2).
  apply/allP => i; rewrite /prs => /mapP[x xl1 ex].
  apply/implyP; rewrite /prs => /mapP[y yl2 ey].
  have exy : x.2 = y.2 by rewrite -ex -ey.
  by rewrite ex (r1 x xl1) (H x y xl1 yl2 exy) exy -(r2 y yl2) eqxx.
Qed.

(** With reduced residues ([a < p]), agreement modulo the shared prime is
    equality. *)
Corollary compat_iff_shared_eq (l1 l2 : seq (nat * nat)) (a1 a2 : nat) :
  pool_wf l1 -> pool_wf l2 -> realizes l1 a1 -> realizes l2 a2 ->
  all (fun x => x.1 < x.2) l1 -> all (fun x => x.1 < x.2) l2 ->
  (a1 = a2 %[mod gcdn (pmod l1) (pmod l2)]
   <-> forall x y, x \in l1 -> y \in l2 -> x.2 = y.2 -> x.1 = y.1).
Proof.
move=> w1 w2 r1 r2 red1 red2.
rewrite (compat_iff_shared w1 w2 r1 r2); split=> H x y xl1 yl2 exy.
- have := H x y xl1 yl2 exy.
  by rewrite (modn_small (allP red1 x xl1)) exy (modn_small (allP red2 y yl2)).
- by rewrite (H x y xl1 yl2 exy).
Qed.

(** ** §5 Existence of the CRT combination *)

Lemma uniq_prs_inj (l : seq (nat * nat)) (x y : nat * nat) :
  uniq (prs l) -> x \in l -> y \in l -> x.2 = y.2 -> x = y.
Proof.
rewrite /prs; elim: l => [|t l IH] //=.
move=> /andP[tNl ul]; rewrite !inE.
move=> /orP[/eqP->|xl] /orP[/eqP->|yl] // e.
- by case/negP: tNl; rewrite e; apply: map_f.
- by case/negP: tNl; rewrite -e; apply: map_f.
- exact: (IH ul xl yl e).
Qed.

(** Every well-formed list is realised by some [a]. *)
Theorem realizes_exists (l : seq (nat * nat)) :
  pool_wf l -> exists a, realizes l a.
Proof.
move=> /andP[pl ul].
pose bb := fun x : nat * nat => maxn x.2 1.
have bb0 : forall x : nat * nat, 0 < bb x by move=> x; rewrite /bb leq_max orbT.
have bbE : forall x, x \in l -> bb x = x.2.
  move=> x xl; rewrite /bb /maxn ltnNge.
  by have := allP pl x.2 (map_f snd xl) => /prime_gt0 ->.
have Hpw : {in l &, forall i j, i.1 == j.1 %[mod gcdn (bb i) (bb j)]}.
  move=> i j il jl; have [->|ne] := eqVneq i j; first by rewrite eqxx.
  have nij : i.2 != j.2.
    apply: contra ne => /eqP e; apply/eqP.
    exact: (uniq_prs_inj ul il jl e).
  have cop : gcdn i.2 j.2 = 1.
    apply/eqP; rewrite -/(coprime _ _) prime_coprime ?(allP pl) ?map_f //.
    by rewrite dvdn_prime2 ?(allP pl) ?map_f.
  by rewrite (bbE i il) (bbE j jl) cop !modn1 eqxx.
have [a Ha] := @crt_seq _ (fun x : nat * nat => x.1) bb l bb0 Hpw.
exists a => x xl; apply/eqP.
by rewrite -(bbE x xl); apply: Ha.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check compat_iff_shared.
Print Assumptions compat_iff_shared.
Check compat_iff_shared_eq.
Print Assumptions compat_iff_shared_eq.
Check realizes_exists.
Print Assumptions realizes_exists.
Print Assumptions gcdn_pmod.
