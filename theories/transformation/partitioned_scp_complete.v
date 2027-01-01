(** * The RTSS 2021 reduction to PARTITIONED-SCP, assembled

    Combines [partitioned_scp.v], [pscp_construction.v], [pscp_crt.v] and
    [pscp_link.v]: for every graph there are congruences that form a
    yes-instance of PARTITIONED-SCP on two parts iff the graph is a yes-instance
    of GENERALIZED GRAPH COLORING.

    The moduli are exponential in the number of vertices, so this shows
    hardness only in the weak sense. The strong hardness theorem is in
    [strong_pscp/hardness.v] and does not use this file's theorem. *)

From mathcomp Require Import boot order.
From PartitionedEDF.uniprocessor Require Import scp_reduction.
From PartitionedEDF.transformation Require Import partitioned_scp
  pscp_construction pscp_crt pscp_link.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Complete.

Variable n : nat.
Variable E : rel 'I_n.
Hypothesis Esym : symmetric E.

(** Distinct primes, one per pair of vertices. *)
Variable p : 'I_n -> 'I_n -> nat.
Hypothesis p_prime : forall i j, i != j -> prime (p i j).
Hypothesis p_sym   : forall i j, p i j = p j i.
Hypothesis p_inj   : forall i x j y, i != x -> j != y -> p i x = p j y ->
                     (i == j) && (x == y) || (i == y) && (x == j).

(** Solvability of each vertex's residue system; proved in
    [pedf_sigma2_capstone.crt_solve_from_primes]. *)
Hypothesis crt_solve :
  exists a : 'I_n -> nat,
    (forall i, a i < b p i) /\
    (forall i j, i != j -> a i %% p i j = r E i j).

(** ** The reduction *)
Theorem thm2_complete (k : nat) :
  exists (a bb : 'I_n -> nat),
    (forall i, a i < bb i) /\
    (ggc_yes E k <->
       exists c : {set 'I_n},
         ~ scp_yes (Aseq a bb c) k /\ ~ scp_yes (Aseq a bb (~: c)) k).
Proof.
have [a [bb [Hab Hcompat]]] :=
  ggc_realizing_construction Esym p_prime p_sym p_inj crt_solve.
exists a, bb; split=> //.
have Hbpos : forall i, 0 < bb i.
  by move=> i; apply: leq_ltn_trans (leq0n (a i)) (Hab i).
have GC : forall S : {set 'I_n}, cosolvable a bb S <-> pairwise_compat a bb S.
  move=> S; have [Hf Hb] := @gen_crt_general n a bb S Hbpos; split.
  - by move=> Hco i j iS jS; exact: (Hf Hco i j iS jS).
  - by move=> Hpw; apply: Hb => i j iS jS; exact: (Hpw i j iS jS).
have VK : forall U : {set 'I_n}, vscp a bb U k <-> scp_yes (Aseq a bb U) k.
  move=> U; have [Hf Hb] := @vscp_iff_scp_yes n a bb U k Hab; split.
  - by move=> Hv; exact: (Hf Hv).
  - by move=> Hs; exact: (Hb Hs).
have VKl : forall U, vscp a bb U k -> scp_yes (Aseq a bb U) k := fun U => proj1 (VK U).
have VKr : forall U, scp_yes (Aseq a bb U) k -> vscp a bb U k := fun U => proj2 (VK U).
have CORE := @ggc_iff_partitioned_scp n E a bb Hcompat GC k.
split.
- move=> /CORE [c [H1 H2]]; exists c; split=> H.
  + exact: (H1 (VKr c H)).
  + exact: (H2 (VKr (~: c) H)).
- move=> [c [H1 H2]]; apply/CORE; exists c; split=> H.
  + exact: (H1 (VKl c H)).
  + exact: (H2 (VKl (~: c) H)).
Qed.

End Complete.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check thm2_complete.
Print Assumptions thm2_complete.
