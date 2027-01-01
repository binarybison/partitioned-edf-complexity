(** * The main theorems

    PAPER: strong hardness of PARTITIONED-SCP at [m = 2] (Theorem 2 in the main
    text, Theorem 11 in the appendix) and of partitioned EDF for every fixed
    [m >= 2] (the hardness half of Theorems 1 and 12).

    Each theorem is about one instance and gives its correctness and its size.

    - [pscp_main]: the constructed PARTITIONED-SCP instance is a yes-instance iff
      the formula is true; the number of congruences is linear in [src_size];
      every modulus is at most [mod_bound (src_size ...)], a fixed polynomial; and
      the instance is well formed.

    - [pedf_main]: for every [m >= 2], the constructed task system is schedulable
      by partitioned EDF on [m] processors iff the formula is true, for every
      legal sporadic release ([pedf_edf_strict]) and for the synchronous periodic
      release ([pedf_edf_syn]); every period is bounded by a fixed polynomial in
      [src_size], and so is the number of tasks, up to an additive [m]; and every
      task has unit cost and a constrained deadline.

    Both hold for every prime supply with the five clauses of
    [pool.prime_supply_spec]. [pscp_main_density] and [pedf_main_density] apply
    them to the explicit supply [supply.pr_ex], so that the instance is a function
    of the formula. Their premises are [dnf_wf], [2 <= m] for the second, and
    [density.density_hyp], pi(2n^2) >= 2n for n >= 2, which is cited and not
    proved.

    The source size [src_size nx phi] is the number of existential variables plus
    the number of terms, plus 2. By [NV_ge_nx] the number of existential variables
    cannot be left out. Universal variables do not appear, because the
    construction has vertices only for literals that occur.

    No statement here is about running time. That the map is computable in
    polynomial time and that the source problem is complete for the second level
    of the polynomial hierarchy are not proved in Rocq; see [docs/guide.md]. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.uniprocessor Require Import scp_reduction.
From PartitionedEDF.transformation Require Import partitioned_scp
  pedf_rider_reduction.
From PartitionedEDF.strong_pscp Require Import source graph pool forced
  colouring hardness supply schedulability edf_strict density witness_nx1
  fixed_m edf_syn.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 The size of the source and the polynomial bounds *)

(** Existential variables plus terms, plus 2. *)
Definition src_size (nx : nat) (phi : dnf) : nat := nx + size phi + 2.

(** The bound on every modulus: a fixed polynomial of degree 14. *)
Definition mod_bound (n : nat) : nat := ((154 * n) * (154 * n).*2) ^ 7.

Lemma leq_exp_base (a b e : nat) : a <= b -> a ^ e <= b ^ e.
Proof. by move=> h; case: e => [|e] //; rewrite leq_exp2r. Qed.

(** The number of congruences is linear in the source size. *)
Lemma NV_le_src_size nx ny phi :
  dnf_wf nx ny phi -> NV nx ny phi <= 22 * src_size nx phi.
Proof.
move=> wf; have := NV_size wf; rewrite /src_size /xx MME /=.
by set s := size phi; lia.
Qed.

(** No bound in terms of [size phi] alone is possible. *)
Lemma NV_ge_nx nx ny phi : 2 * nx <= NV nx ny phi.
Proof.
by have := kk_le_NV nx ny phi; have := nx_lt_xx nx ny phi; rewrite kkE; lia.
Qed.

Lemma bv_le_mod_bound nx ny phi pr i :
  prime_supply_spec nx ny phi pr -> dnf_wf nx ny phi ->
  bv nx ny phi pr i <= mod_bound (src_size nx phi).
Proof.
move=> ps wf; apply: leq_trans (bv_poly i ps) _; rewrite /mod_bound.
have h : pool_size nx ny phi <= 154 * src_size nx phi.
  { by have := pool_size_le nx ny phi; have := NV_le_src_size wf; lia. }
by apply: leq_exp_base; apply: leq_mul; [exact: h | rewrite leq_double].
Qed.

Lemma encodeA_mod_bound nx ny phi pr :
  prime_supply_spec nx ny phi pr -> dnf_wf nx ny phi ->
  forall ab, ab \in encodeA nx ny phi pr -> ab.2 <= mod_bound (src_size nx phi).
Proof. by move=> ps wf ab /mapP[i _ ->] /=; exact: bv_le_mod_bound. Qed.

(** ** §2 PARTITIONED-SCP on two parts *)

Theorem pscp_main nx ny phi pr :
  prime_supply_spec nx ny phi pr -> dnf_wf nx ny phi ->
  let n := src_size nx phi in
  let A := encodeA nx ny phi pr in
  let k := kk nx ny phi in
  [/\ partitioned_scp_yes A k 2 <-> sigma2_yes nx ny phi,
      size A <= 22 * n,
      forall ab, ab \in A -> ab.1 < ab.2 /\ ab.2 <= mod_bound n
    & 1 < k <= size A].
Proof.
move=> ps wf n A k; have core := prime_supply_coreW ps; split.
- exact: strong_pscp_hard core wf.
- by rewrite /A size_encodeA; exact: NV_le_src_size.
- move=> ab Hab; split; last exact: encodeA_mod_bound ps wf ab Hab.
  by case: (encodeA_wf core Hab).
- by rewrite kk_gt1 K_le_size_encodeA.
Qed.

(** ** §3 Partitioned EDF for every fixed number of processors *)

(** The constructed task system: the encoding of the congruences with its
    riders, and [m - 2] blocker tasks [(1,1,1)]. *)
Definition pedf_instance (nx ny : nat) (phi : dnf) (pr : pname -> nat) (m : nat)
    : seq task :=
  rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) (Task 1 1 1).

Theorem pedf_main m nx ny phi pr :
  2 <= m -> prime_supply_spec nx ny phi pr -> dnf_wf nx ny phi ->
  let n := src_size nx phi in
  let ts := pedf_instance nx ny phi pr m in
  [/\ pedf_edf_strict ts m <-> sigma2_yes nx ny phi,
      pedf_edf_syn ts m <-> sigma2_yes nx ny phi,
      size ts <= 22 * n * mod_bound n + 22 * n + m
    & forall t, t \in ts ->
        [/\ tcost t = 1, 0 < tdl t, tdl t <= tper t
          & tper t <= mod_bound n * (22 * n) + 22 * n + 1]].
Proof.
move=> Hm ps wf n ts; have core := prime_supply_coreW ps.
have hB : forall ab, ab \in encodeA nx ny phi pr -> ab.2 <= mod_bound n.
  { exact: encodeA_mod_bound ps wf. }
have hN : size (encodeA nx ny phi pr) <= 22 * n.
  { by rewrite size_encodeA; exact: NV_le_src_size. }
have [_ Esz _ Hshape] := fixed_m_instance_shape m core.
split.
- exact: pedf_sigma2_hard_sched_strict_fixed_m Hm _ _ _ _ core wf.
- exact: pedf_sigma2_hard_sched_edf_syn_fixed_m Hm _ _ _ _ core wf.
- rewrite /ts /pedf_instance Esz.
  have hS : \sum_(ab <- encodeA nx ny phi pr) ab.2
            <= size (encodeA nx ny phi pr) * mod_bound n.
  { rewrite -sum1_size big_distrl /= big_seq [X in _ <= X]big_seq.
    by apply: leq_sum => ab /hB; rewrite mul1n. }
  by have := leq_mul hN (leqnn (mod_bound n)); lia.
- move=> t Ht; have [Hc Hp Hd Hdp] := Hshape t Ht; split=> //.
  move: Ht; rewrite mem_cat => /orP[|]; last first.
  { by rewrite mem_nseq => /andP[_ /eqP ->]; rewrite /tper /=; lia. }
  move=> /rider_encode_shapeP
     [[a [b [y [Hin _ _ ->]]]] | [a [b [Hin _ ->]]] | ->]; rewrite /tper /=.
  + by have := leq_mul (hB _ Hin) hN; rewrite /=; lia.
  + by have := leq_mul (hB _ Hin) hN; rewrite /=; lia.
  + by lia.
Qed.

(** ** §4 The explicit map

    [pr_ex nx ny phi] assigns the first primes of the window
    [plo nx ny phi .. 2 * N^2], with [N = pool_size nx ny phi], to the names the
    construction uses. *)

Lemma pr_ex_spec_of_density :
  density_hyp -> forall nx ny phi, prime_supply_spec nx ny phi (pr_ex nx ny phi).
Proof. by move=> D nx ny phi; apply: pr_ex_spec; exact: supply_ok_of_density. Qed.

Theorem pscp_main_density :
  density_hyp -> forall nx ny phi, dnf_wf nx ny phi ->
  let n := src_size nx phi in
  let A := encodeA nx ny phi (pr_ex nx ny phi) in
  let k := kk nx ny phi in
  [/\ partitioned_scp_yes A k 2 <-> sigma2_yes nx ny phi,
      size A <= 22 * n,
      forall ab, ab \in A -> ab.1 < ab.2 /\ ab.2 <= mod_bound n
    & 1 < k <= size A].
Proof. by move=> D nx ny phi wf; apply: pscp_main wf; exact: pr_ex_spec_of_density. Qed.

Theorem pedf_main_density :
  density_hyp -> forall m nx ny phi, 2 <= m -> dnf_wf nx ny phi ->
  let n := src_size nx phi in
  let ts := pedf_instance nx ny phi (pr_ex nx ny phi) m in
  [/\ pedf_edf_strict ts m <-> sigma2_yes nx ny phi,
      pedf_edf_syn ts m <-> sigma2_yes nx ny phi,
      size ts <= 22 * n * mod_bound n + 22 * n + m
    & forall t, t \in ts ->
        [/\ tcost t = 1, 0 < tdl t, tdl t <= tper t
          & tper t <= mod_bound n * (22 * n) + 22 * n + 1]].
Proof.
by move=> D m nx ny phi Hm wf; apply: pedf_main Hm _ wf; exact: pr_ex_spec_of_density.
Qed.

(** ** §5 Both answers occur

    The instance built from [witness_nx1.phiA] (true) is schedulable on every
    [m >= 2] processors, and the one from [witness_nx1.phiB] (false) is not. The
    supply condition is checked by computation, so [density_hyp] is not
    assumed. *)

Corollary pedf_main_yes m : 2 <= m ->
  pedf_edf_strict (pedf_instance 1 1 phiA (pr_ex 1 1 phiA) m) m.
Proof.
move=> Hm.
have [H _ _ _] := pedf_main Hm (pr_ex_spec supply_ok_phiA) dnf_wf_phiA.
by apply/H; exact: sigma2_yes_phiA.
Qed.

Corollary pedf_main_no m : 2 <= m ->
  ~ pedf_edf_strict (pedf_instance 1 1 phiB (pr_ex 1 1 phiB) m) m.
Proof.
move=> Hm.
have [H _ _ _] := pedf_main Hm (pr_ex_spec supply_ok_phiB) dnf_wf_phiB.
by move/H; exact: sigma2_no_phiB.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check NV_le_src_size.
Print Assumptions NV_le_src_size.
Check NV_ge_nx.
Print Assumptions NV_ge_nx.
Check pscp_main.
Print Assumptions pscp_main.
Check pedf_main.
Print Assumptions pedf_main.
Check pscp_main_density.
Print Assumptions pscp_main_density.
Check pedf_main_density.
Print Assumptions pedf_main_density.
Check pedf_main_yes.
Print Assumptions pedf_main_yes.
Check pedf_main_no.
Print Assumptions pedf_main_no.
