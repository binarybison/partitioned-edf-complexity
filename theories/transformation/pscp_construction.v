(** * The congruences of the RTSS 2021 reduction

    The construction of Ekberg and Baruah (RTSS 2021), after Leung and
    Whitehead: one prime [p i j] per pair of vertices, and modulus
    [b i = ∏_{j ≠ i} p i j] for vertex [i]. The theorem of this file says that
    the congruences realize the edge relation:

        a i ≡ a j (mod gcd (b i) (b j))  =  E i j      (for i ≠ j).

    The moduli are products of [n - 1] primes, hence exponential in [n]. The
    strong hardness proof of the paper does not use this construction; see
    [pedf_sigma2_capstone.v].

    The primes [p] and the solvability [crt_solve] of each vertex's residue
    system are section hypotheses. [pedf_sigma2_capstone.crt_solve_from_primes]
    proves the second from the first. *)
From mathcomp Require Import boot order.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Construction.

Variable n : nat.
Variable E : rel 'I_n.
Hypothesis Esym : symmetric E.

(** Distinct primes: p i j is prime for i≠j, symmetric, and injective on
    unordered pairs. *)
Variable p : 'I_n -> 'I_n -> nat.
Hypothesis p_prime : forall i j, i != j -> prime (p i j).
Hypothesis p_sym   : forall i j, p i j = p j i.
Hypothesis p_inj   : forall i x j y, i != x -> j != y -> p i x = p j y ->
                     ((i == j) && (x == y)) || ((i == y) && (x == j)).

(** b_i := product of the primes touching vertex i. *)
Definition b (i : 'I_n) : nat := \prod_(x | x != i) p i x.

(** Residues: the larger index gets 0; the smaller index gets 0 if there is an
    edge, and 1 otherwise. *)
Definition r (i j : 'I_n) : nat :=
  if (i < j)%N then (if E i j then 0 else 1) else 0.

(** Each vertex's residue system has a solution below b i. *)
Hypothesis crt_solve :
  exists a : 'I_n -> nat,
    (forall i, a i < b i) /\
    (forall i j, i != j -> a i %% p i j = r i j).

(** ** Divisibility and gcd *)

(** Splitting off the shared prime: [b i = p i j * (the other primes at i)]. *)
Lemma b_split i j : i != j -> b i = p i j * \prod_(x | (x != i) && (x != j)) p i x.
Proof.
move=> ij; have ji : j != i by rewrite eq_sym.
by rewrite /b (bigD1 j ji).
Qed.

(** The only prime common to b_i and b_j is p_{ij}: gcd(b_i,b_j) = p_{ij}. *)
Lemma gcd_b i j : i != j -> gcdn (b i) (b j) = p i j.
Proof.
move=> ij; have ji : j != i by rewrite eq_sym.
rewrite (b_split ij) (b_split ji) (p_sym j i).
set P1 := \prod_(x | (x != i) && (x != j)) p i x.
set P2 := \prod_(x | (x != j) && (x != i)) p j x.
rewrite ![p i j * _]mulnC -muln_gcdl.
suff cop : coprime P1 P2 by move: cop; rewrite /coprime => /eqP ->; rewrite mul1n.
rewrite /P1; apply: (big_ind (fun z => coprime z P2)).
- exact: coprime1n.
- by move=> u v cu cv; rewrite coprimeMl cu cv.
- move=> x /andP[xi xj]; have ix : i != x by rewrite eq_sym.
  rewrite /P2; apply: (big_ind (fun z => coprime (p i x) z)).
  + exact: coprimen1.
  + by move=> u v cu cv; rewrite coprimeMr cu cv.
  + move=> y /andP[yj yi]; have jy : j != y by rewrite eq_sym.
    rewrite (prime_coprime _ (p_prime ix)) (dvdn_prime2 (p_prime ix) (p_prime jy)).
    apply/negP => /eqP epq.
    case/orP: (p_inj ix jy epq) => /andP[/eqP a1 _].
    * by rewrite a1 eqxx in ij.
    * by rewrite a1 eqxx in yi.
Qed.

(** ** The residues agree exactly on edges *)

Lemma r_eq_E i j : i != j -> (r i j == r j i) = E i j.
Proof.
move=> ij; rewrite /r.
case: (ltngtP (i : nat) (j : nat)) => [lt|gt|e].
- by case: (E i j).
- by rewrite (Esym i j); case: (E j i).
- by move/val_inj: e => e; rewrite e eqxx in ij.
Qed.

(** ** The construction realizes the edge relation *)
Theorem ggc_realizing_construction :
  exists (a bb : 'I_n -> nat),
    (forall i, a i < bb i) /\
    (forall i j, i != j -> (a i == a j %[mod gcdn (bb i) (bb j)]) = E i j).
Proof.
have [a [Ha Hr]] := crt_solve.
exists a, b; split=> // i j ij.
have ji : j != i by rewrite eq_sym.
rewrite (gcd_b ij).
have hj : a j %% p i j = r j i by rewrite (p_sym i j) (Hr j i ji).
by rewrite (Hr i j ij) hj r_eq_E.
Qed.

End Construction.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions ggc_realizing_construction.
