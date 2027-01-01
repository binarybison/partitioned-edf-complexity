(** * The prime supply from a prime-density inequality

    PAPER: the prime supply from [π(2n²) ≥ 2n] (Section B.7.2, and item 1 of the
    cited facts in Section B.8).

    [supply.v] gives a prime supply with all five clauses under the condition
    [supply_ok nx ny phi]: the window [plo .. pcap] contains at least [pool_size]
    primes. This file derives [supply_ok] for every instance from

      [density_hyp := forall n, 2 <= n -> 2 * n <= primepi (2 * n ^ 2)],

    where [primepi x] is the number of primes [<= x]. [density_hyp] is a premise
    of the theorems below. It is cited, not proved.

    ** Why [density_hyp] holds

    J. B. Rosser and L. Schoenfeld, "Approximate formulas for some functions of
    prime numbers", Illinois J. Math. 6 (1962) 64-94, Theorem 3 and its corollary:
    [p_k < k (ln k + ln ln k)] for every [k >= 6], where [p_k] is the [k]-th prime.

    - For [n >= 3] put [k = 2n >= 6]. Then
        p_(2n) < 2n (ln 2n + ln ln 2n) <= 2n * n = 2n^2.
      The second inequality holds because g(n) := n - ln(2n) - ln ln(2n) has
      g(3) = 3 - 1.7918 - 0.5832 > 0.62 and
      g'(n) = 1 - 1/n - 1/(n ln 2n) >= 1 - 1/3 - 1/(3 ln 6) > 0.48 for n >= 3.
      So at least 2n primes are less than 2n^2.
    - For [n = 2], pi(8) = 4.

    [density_small] checks the inequality by computation for [2 <= n <= 50]. It
    holds with equality at [n = 2] ([density_tight]) and fails at [n = 1]
    ([density_fails_at_1]).

    ** The derivation of [supply_ok]

    The names of the anchor primes are distinct, so [2x + 2p <= N] with
    [N = pool_size] (§3). Hence all lower bounds of the window are at most
    [max 5 N], and at most [N] primes lie below the window ([cntp_plo_le]). With
    at least [2N] primes up to [2N^2], at least [N] are in the window (§4). *)

From HB Require Import structures.
From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.uniprocessor Require Import scp_reduction.
From PartitionedEDF.transformation Require Import partitioned_scp
  pedf_rider_reduction.
From PartitionedEDF.strong_pscp Require Import source graph pool hardness
  supply schedulability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
(* Rocq >= 9.2 lists the side conditions of [rewrite] first; keep the old order. *)
Set SsrOldRewriteGoalsOrder.

(** ** §1 The prime-counting function

    [primepi x] is the number of primes [<= x], and [cntp m] the number of primes
    [< m]. *)

Definition primepi (x : nat) : nat := count prime (iota 0 x.+1).

Definition cntp (m : nat) : nat := count prime (iota 0 m).

Lemma primepiE x : primepi x = cntp x.+1.
Proof. by []. Qed.

Lemma cntp_le m : cntp m <= m.
Proof. by rewrite /cntp -[X in _ <= X](size_iota 0 m) count_size. Qed.

Lemma cntp_split a b : cntp (a + b) = cntp a + count prime (iota a b).
Proof. by rewrite /cntp iotaD count_cat add0n. Qed.

Lemma cntp_mono a b : a <= b -> cntp a <= cntp b.
Proof. by move=> h; rewrite -(subnKC h) cntp_split leq_addr. Qed.

Lemma cntp_maxn a b : cntp (maxn a b) <= maxn (cntp a) (cntp b).
Proof.
(* [leqP] already rewrites [maxn a b] to the larger argument in each case. *)
by case: (leqP a b) => _; rewrite ?leq_maxl ?leq_maxr.
Qed.

(** Only 2 and 3 lie below 5. *)
Lemma cntp5 : cntp 5 = 2.
Proof. by vm_compute. Qed.

(** ** §2 The hypothesis *)

Definition density_hyp : Prop :=
  forall n, 2 <= n -> 2 * n <= primepi (2 * n ^ 2).

(** It holds for [2 <= n <= 50], by computation. *)
Lemma density_small n : 2 <= n <= 50 -> 2 * n <= primepi (2 * n ^ 2).
Proof.
move=> /andP[h1 h2].
have H : all (fun n => 2 * n <= primepi (2 * n ^ 2)) (iota 2 49) by vm_compute.
by apply: (allP H); rewrite mem_iota; lia.
Qed.

(** It is tight at [n = 2], cannot be made strict, and fails at [n = 1]. *)
Lemma density_tight : primepi (2 * 2 ^ 2) = 2 * 2.
Proof. by vm_compute. Qed.

Lemma density_not_strict :
  ~ (forall n, 2 <= n -> 2 * n < primepi (2 * n ^ 2)).
Proof. by move=> /(_ 2 isT); vm_compute. Qed.

Lemma density_fails_at_1 : ~ (2 * 1 <= primepi (2 * 1 ^ 2)).
Proof. by vm_compute. Qed.

(** ** §3 The window

    Every anchor has its own prime name, so the pool has at least [2x + 2p]
    distinct names. *)

Section Window.

Variables (nx ny : nat) (phi : dnf).

Local Notation N := (pool_size nx ny phi).

Definition anchor_names : seq pname :=
  [seq nanch v | v <- vlist nx ny phi & anch_k v].

Lemma anchor_names_uniq : uniq anchor_names.
Proof.
rewrite /anchor_names map_inj_in_uniq; first exact/filter_uniq/vlist_uniq.
move=> a b; rewrite !mem_filter => /andP[ha _] /andP[hb _] e.
by apply/eqP; rewrite -(nanch_eq ha hb) e.
Qed.

Lemma size_anchor_names : size anchor_names = 2 * xx nx ny phi + 2 * nx.
Proof. by rewrite /anchor_names size_map size_filter count_anch_vlist. Qed.

Lemma anchor_names_sub : {subset anchor_names <= undup (pool_all nx ny phi)}.
Proof.
move=> nm /mapP[v]; rewrite mem_filter => /andP[av hv] ->.
rewrite mem_undup; apply/flattenP.
exists [seq x.2 | x <- pool_names nx ny phi v]; first by apply/mapP; exists v.
apply/mapP; exists (0, nanch v) => //.
by rewrite /pool_names /apart av mem_cat inE eqxx.
Qed.

Theorem anchors_le_pool_size : 2 * xx nx ny phi + 2 * nx <= N.
Proof.
rewrite -size_anchor_names /pool_size.
exact: uniq_leq_size anchor_names_uniq anchor_names_sub.
Qed.

Lemma pool_size_ge2 : 2 <= N.
Proof. by have := anchors_le_pool_size; have := xx_gt0 nx ny phi; lia. Qed.

Lemma nx2_le_pool_size : 2 * nx <= N.
Proof. by have := anchors_le_pool_size; lia. Qed.

Lemma ninst_le_pool_size : ninst nx ny phi <= N.
Proof.
rewrite /ninst; have := anchors_le_pool_size; have := xx_gt0 nx ny phi.
by case: (xx nx ny phi) => [|x] //=; lia.
Qed.

(** The window's lower end is at most [max 5 N]. *)
Lemma plo_le : plo nx ny phi <= maxn 5 N.
Proof.
rewrite /plo; have := nx2_le_pool_size; have := ninst_le_pool_size; lia.
Qed.

(** At most [N] primes lie below the window. *)
Theorem cntp_plo_le : cntp (plo nx ny phi) <= N.
Proof.
rewrite /plo; apply: leq_trans (cntp_maxn _ _) _; rewrite cntp5 geq_max.
rewrite pool_size_ge2 /=; apply: leq_trans (cntp_le _) _.
by have := nx2_le_pool_size; have := ninst_le_pool_size; lia.
Qed.

(** The upper end of the window is [2N^2]. *)
Lemma pcap_sq : pcap nx ny phi = 2 * N ^ 2.
Proof. by rewrite /pcap -mul2n; lia. Qed.

Lemma plo_le_cap : plo nx ny phi <= (pcap nx ny phi).+1.
Proof.
have := plo_le; have := pool_size_ge2; rewrite pcap_sq; nia.
Qed.

(** The number of primes in the window. *)
Lemma size_pcand_cntp :
  size (pcand nx ny phi) + cntp (plo nx ny phi) = primepi (pcap nx ny phi).
Proof.
rewrite /pcand size_filter primepiE -{2}(subnKC plo_le_cap) cntp_split.
by rewrite addnC.
Qed.

End Window.

(** ** §4 [supply_ok] on every instance *)

Theorem supply_ok_of_density :
  density_hyp -> forall nx ny phi, supply_ok nx ny phi.
Proof.
move=> D nx ny phi.
have h2 := pool_size_ge2 nx ny phi.
have hD := D _ h2; rewrite -pcap_sq in hD.
have hs := size_pcand_cntp nx ny phi.
have hc := cntp_plo_le nx ny phi.
rewrite /supply_ok.
have -> : size (ptbl nx ny phi) = pool_size nx ny phi by [].
lia.
Qed.

(** ** §5 The full prime supply, and the theorems with the modulus bound *)

Corollary prime_supply_spec_exists_of_density :
  density_hyp -> forall nx ny phi, exists pr, prime_supply_spec nx ny phi pr.
Proof.
by move=> D nx ny phi; apply: prime_supply_spec_exists; exact: supply_ok_of_density.
Qed.

(** PARTITIONED-SCP on two parts: for every well-formed formula there is a full
    prime supply for which the constructed congruences decide the formula and
    every modulus is at most [(2N^2)^7]. *)
Theorem strong_pscp_hard_poly_of_density :
  density_hyp -> forall nx ny phi, dnf_wf nx ny phi ->
  exists pr, prime_supply_spec nx ny phi pr
    /\ (partitioned_scp_yes (encodeA nx ny phi pr) (kk nx ny phi) 2
        <-> sigma2_yes nx ny phi)
    /\ (forall i, bv nx ny phi pr i
                  <= (pool_size nx ny phi * (pool_size nx ny phi).*2) ^ 7).
Proof.
move=> D nx ny phi wf.
have [pr ps] := prime_supply_spec_exists_of_density D nx ny phi.
have [H Hb] := strong_pscp_hard_poly ps wf.
by exists pr; split; last split.
Qed.

(** The same for partitioned EDF on two processors, in the feasibility form of
    [schedulability.v]. *)
Theorem pedf_sigma2_hard_sched_poly_of_density :
  density_hyp -> forall nx ny phi, dnf_wf nx ny phi ->
  exists pr, prime_supply_spec nx ny phi pr
    /\ (pedf_edf_schedulable
          (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
        <-> sigma2_yes nx ny phi)
    /\ (forall i, bv nx ny phi pr i
                  <= (pool_size nx ny phi * (pool_size nx ny phi).*2) ^ 7).
Proof.
move=> D nx ny phi wf.
have [pr ps] := prime_supply_spec_exists_of_density D nx ny phi.
exists pr; split=> //; split.
- exact: pedf_sigma2_hard_sched (prime_supply_coreW ps) wf.
- by move=> i; exact: bv_poly ps.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print density_hyp.

Check density_small.
Print Assumptions density_small.
Check density_tight.
Print Assumptions density_tight.
Check density_not_strict.
Print Assumptions density_not_strict.
Check density_fails_at_1.
Print Assumptions density_fails_at_1.

Check anchors_le_pool_size.
Print Assumptions anchors_le_pool_size.
Check pool_size_ge2.
Print Assumptions pool_size_ge2.
Check nx2_le_pool_size.
Print Assumptions nx2_le_pool_size.
Check ninst_le_pool_size.
Print Assumptions ninst_le_pool_size.
Check plo_le.
Print Assumptions plo_le.
Check cntp_plo_le.
Print Assumptions cntp_plo_le.
Check size_pcand_cntp.
Print Assumptions size_pcand_cntp.

Check supply_ok_of_density.
Print Assumptions supply_ok_of_density.
Check prime_supply_spec_exists_of_density.
Print Assumptions prime_supply_spec_exists_of_density.
Check strong_pscp_hard_poly_of_density.
Print Assumptions strong_pscp_hard_poly_of_density.
Check pedf_sigma2_hard_sched_poly_of_density.
Print Assumptions pedf_sigma2_hard_sched_poly_of_density.
