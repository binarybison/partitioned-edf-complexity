(** * PARTITIONED-SCP as a colouring problem

    PAPER: Lemma 13, and the combinatorial core of the reduction of Ekberg and
    Baruah described below.

    P. Ekberg and S. Baruah, "Partitioned scheduling of recurrent real-time
    tasks", RTSS 2021 (RTSS'21 below), reduce GENERALIZED GRAPH COLORING to
    PARTITIONED-SCP. The core of that reduction is the equivalence

        ggc_yes E k  <->  partitioned_scp_yes2 a b k.

    It holds for every graph [E] and every list of congruences
    [x ≡ a i (mod b i)] whose compatibility graph is [E]: a set of congruences
    with a common solution is a clique, so a partition without [k]
    simultaneously solvable congruences in one part is a 2-colouring without a
    monochromatic [k]-clique.

    Two facts are section hypotheses here, hence premises of the theorem, and
    are proved elsewhere:
    - [Hcompat]: the congruences realize the edge relation
      ([pool.realization] for the construction of the paper,
      [pscp_construction.v] for the one of RTSS'21);
    - [gen_crt]: the generalized Chinese remainder theorem ([pscp_crt.v]). *)

From mathcomp Require Import boot order.
From PartitionedEDF.uniprocessor Require Import scp_reduction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section GGCtoPSCP.

(** A graph on [n] vertices: a symmetric, irreflexive edge relation. *)
Variable n : nat.
Variable E : rel 'I_n.
Hypothesis Esym : symmetric E.
Hypothesis Eirr : irreflexive E.

Definition clique (S : {set 'I_n}) : Prop :=
  {in S &, forall i j, i != j -> E i j}.

Definition has_kclique (U : {set 'I_n}) (k : nat) : Prop :=
  exists2 S : {set 'I_n}, (S \subset U) && (#|S| == k) & clique S.

(** GENERALIZED GRAPH COLORING: a 2-colouring ([c] and [~: c]) without a
    monochromatic [k]-clique. *)
Definition ggc_yes (k : nat) : Prop :=
  exists c : {set 'I_n}, ~ has_kclique c k /\ ~ has_kclique (~: c) k.

(** One congruence [(a i, b i)] per vertex. *)
Variable a b : 'I_n -> nat.
Definition compat (i j : 'I_n) : bool := a i == a j %[mod gcdn (b i) (b j)].

Lemma compat_refl i : compat i i.
Proof. by rewrite /compat eqxx. Qed.

(** The congruences realize the edge relation. *)
Hypothesis Hcompat : forall i j, i != j -> compat i j = E i j.

Definition cosolvable (S : {set 'I_n}) : Prop :=
  exists x : nat, forall i, i \in S -> x == a i %[mod b i].

Definition pairwise_compat (S : {set 'I_n}) : Prop :=
  {in S &, forall i j, compat i j}.

(** The generalized Chinese remainder theorem. *)
Hypothesis gen_crt : forall S : {set 'I_n}, cosolvable S <-> pairwise_compat S.

(** One direction of it is immediate. *)
Lemma cosolvable_pairwise (S : {set 'I_n}) : cosolvable S -> pairwise_compat S.
Proof.
case=> x Hx i j iS jS; rewrite /compat.
have gi : gcdn (b i) (b j) %| b i by exact: dvdn_gcdl.
have gj : gcdn (b i) (b j) %| b j by exact: dvdn_gcdr.
apply/eqP.
rewrite -(modn_dvdm (a i) gi) -(eqP (Hx i iS)) (modn_dvdm x gi).
by rewrite -(modn_dvdm (a j) gj) -(eqP (Hx j jS)) (modn_dvdm x gj).
Qed.

(** A clique is a set of pairwise compatible congruences. *)
Lemma clique_pairwise_compat (S : {set 'I_n}) : clique S <-> pairwise_compat S.
Proof.
split=> H i j iS jS.
- case: (eqVneq i j) => [->|ne]; first exact: compat_refl.
  by rewrite Hcompat //; apply: H.
- move=> ne; rewrite -Hcompat //; exact: H.
Qed.

Lemma cosolvable_clique (S : {set 'I_n}) : cosolvable S <-> clique S.
Proof.
split=> H.
- by apply/clique_pairwise_compat; apply/gen_crt.
- by apply/gen_crt; apply/clique_pairwise_compat.
Qed.

(** SCP over a vertex set: some size-[k] subset is simultaneously solvable. *)
Definition vscp (U : {set 'I_n}) (k : nat) : Prop :=
  exists2 S : {set 'I_n}, (S \subset U) && (#|S| == k) & cosolvable S.

(** SCP over [U] holds iff [U] contains a [k]-clique. *)
Lemma vscp_has_kclique (U : {set 'I_n}) (k : nat) :
  vscp U k <-> has_kclique U k.
Proof.
split; case=> S HS Hc; exists S => //.
- exact/cosolvable_clique.
- exact/cosolvable_clique.
Qed.

(** PARTITIONED-SCP with two parts: a 2-partition ([c] and [~: c]) with neither
    part in SCP. *)
Definition partitioned_scp_yes2 (k : nat) : Prop :=
  exists c : {set 'I_n}, ~ vscp c k /\ ~ vscp (~: c) k.

(** ** The equivalence *)
Theorem ggc_iff_partitioned_scp (k : nat) :
  ggc_yes k <-> partitioned_scp_yes2 k.
Proof.
have nb : forall U, ~ vscp U k <-> ~ has_kclique U k.
  by move=> U; split=> H H'; apply: H; apply/vscp_has_kclique; exact: H'.
by split; case=> c [H1 H2]; exists c; split; apply/nb.
Qed.

End GGCtoPSCP.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check ggc_iff_partitioned_scp.
Print Assumptions ggc_iff_partitioned_scp.
Print Assumptions clique_pairwise_compat.
Print Assumptions cosolvable_pairwise.
