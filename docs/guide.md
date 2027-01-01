# Guide to the Rocq development

The development proves that the reduction behind the following theorem is correct.

> For every fixed `m ≥ 2`, deciding whether a system of constrained-deadline sporadic or
> synchronous periodic tasks is schedulable by partitioned EDF on `m` identical processors is
> strongly Σ₂ᵖ-complete. Hardness holds already when every task has unit execution cost.

It formalizes the AI-derived proof in the paper, which Section 4 summarizes and Appendix B gives in full.
Section, theorem and table numbers are those of the full version, with appendices. The paper's other proof,
the human-derived one, uses a different reduction and is not formalized here.

**What is machine-checked.** The correctness of the reduction, and the polynomial size of its output
given a cited bound on the density of primes. Three classical facts and the membership half of the
theorem are not; see [What is proved and what is cited](#what-is-proved-and-what-is-cited). So this
is a machine-checked reduction plus cited facts, not a machine-checked completeness theorem.

## The main theorem

[`main_theorems.v`](../theories/strong_pscp/main_theorems.v) contains:

```coq
Theorem pedf_main m nx ny phi pr :
  2 <= m -> prime_supply_spec nx ny phi pr -> dnf_wf nx ny phi ->
  let n  := src_size nx phi in
  let ts := pedf_instance nx ny phi pr m in
  [/\ pedf_edf_strict ts m <-> sigma2_yes nx ny phi,
      pedf_edf_syn ts m <-> sigma2_yes nx ny phi,
      size ts <= 22 * n * mod_bound n + 22 * n + m
    & forall t, t \in ts ->
        [/\ tcost t = 1, 0 < tdl t, tdl t <= tper t
          & tper t <= mod_bound n * (22 * n) + 22 * n + 1]].
```

In words: take any formula `∃x ∀y φ` with at most three distinct literals per term, and any choice
of primes that meets the five conditions of `prime_supply_spec`. Then the constructed task system is
schedulable by partitioned EDF on `m` processors exactly when the formula is true, for sporadic and
for synchronous periodic tasks. All task parameters are bounded by fixed polynomials in the size
of the formula, and so is the number of tasks, up to an additive `m`. Every task has unit cost and a
constrained deadline.

| Name | Meaning |
|---|---|
| `sigma2_yes nx ny phi` | The formula `∃x ∀y φ(x, y)` is true. |
| `dnf_wf nx ny phi` | Every term has at most three distinct literals, and every variable index is in range. |
| `pedf_instance nx ny phi pr m` | The constructed task system: the encoded congruences with their riders, and `m - 2` blocker tasks `(1,1,1)`. |
| `pedf_edf_strict ts m` | `ts` splits into `m` parts such that, for every legal sporadic release of a part, the schedule of Prosa's EDF uniprocessor scheduler meets every deadline. |
| `pedf_edf_syn ts m` | The same for the synchronous periodic release of each part. |
| `src_size nx phi` | `nx + size phi + 2`: existential variables plus terms, plus 2. |
| `mod_bound n` | `((154n)(308n))⁷`, which bounds every modulus. |
| `prime_supply_spec nx ny phi pr` | `pr` names distinct primes that are large enough for the residues (clauses 1 to 4) and at most `2N²`, where `N` is the number of primes used (clause 5). |

`pscp_main` is the corresponding theorem for PARTITIONED-SCP on two parts.

`pedf_main_density` and `pscp_main_density` fix `pr` to an explicit choice, so that the instance is
a function of the formula. Besides `dnf_wf` (and `2 ≤ m`), their only premise is

```coq
density_hyp : forall n, 2 <= n -> 2 * n <= primepi (2 * n ^ 2)     (* π(2n²) ≥ 2n *)
```

which is cited, not proved.

### Statements with fewer premises

Correctness alone does not need clause 5. The following theorems assume only `prime_supply_core`
(clauses 1 to 4), which `prime_supply_core_exists` in `supply.v` proves satisfiable for every
formula.

| Theorem | File | Statement |
|---|---|---|
| `strong_pscp_hard` | `hardness.v` | PARTITIONED-SCP on two parts |
| `pedf_sigma2_hard_sched_strict`, `..._strict_fixed_m` | `edf_strict.v`, `edf_syn.v` | Partitioned EDF for sporadic tasks, `m = 2` and every fixed `m ≥ 2` |
| `pedf_sigma2_hard_sched_edf_syn`, `..._edf_syn_fixed_m` | `edf_syn.v` | Partitioned EDF for synchronous periodic tasks, `m = 2` and every fixed `m ≥ 2` |
| `pedf_sigma2_hard_sched`, `..._sched_fixed_m` | `schedulability.v`, `fixed_m.v` | Partitioned feasibility for sporadic tasks, `m = 2` and every fixed `m ≥ 2`: for every legal release of a part, some valid schedule meets every deadline |
| `pedf_sigma2_hard`, `..._hard_fixed_m` | `hardness.v`, `fixed_m.v` | The demand criterion, `dbf(ℓ) ≤ ℓ` for every part, `m = 2` and every fixed `m ≥ 2` |

For unit-cost tasks with positive periods and deadlines these predicates are proved equivalent
(`pedf_edf_strict_iff_schedulable`, `pedf_edf_strict_iff_feasible`, `pedf_edf_syn_iff_strict`). The
variants whose names end in `_exists` have no premise on the primes. They say nothing about the size
of the instance, so on their own they have no complexity content.

## Building and checking

The development needs Rocq 9.2, MathComp 2.6 and [Prosa](https://prosa.mpi-sws.org) 0.7. With
[opam](https://opam.ocaml.org) 2.1 or later:

```sh
make setup          # creates a local opam switch in ./_opam
eval $(opam env)
make -j4
```

Every main statement is followed by `Print Assumptions`.

- `make check` compiles everything from scratch and verifies that each of these reports
  *Closed under the global context*, that is, no axioms.
- `make rocqchk` rechecks `main_theorems.v` and everything it uses, including the parts of MathComp
  and Prosa, with Rocq's standalone checker.
- `make validate` compares the graph defined in `graph.v` with an independent Python implementation;
  see [`validation/`](../validation/README.md).

To audit the statements and leave the proofs to the kernel, read `main_theorems.v` and the
definitions in the table above, including `cenc` (the translation of a task system into Prosa's tasks)
and `syn_arr` (the synchronous periodic release). Then read the Prosa definitions they use:
`valid_arrival_sequence`, `all_jobs_from_taskset`, `taskset_respects_max_arrivals`,
`arrivals_have_valid_job_costs`, `uni_schedule` with the `EDF` policy, `job_deadline_from_task_deadline`,
and `all_deadlines_of_arrivals_met`.

## From the paper to Rocq

Numbers are those of Appendix B, with the main text's numbers in parentheses.

| Paper | Rocq |
|---|---|
| **The transformation (Appendix B.4)** | |
| Lemmas 5 and 6: demand of a block | `block_dbf_diag`, `block_dbf_closed` (`scp_reduction.v`) |
| Definition 18: `enc(A, k, m)` | `rider_encode A k m` (`pedf_rider_reduction.v`) |
| Lemmas 7 and 8: rider demand, total demand | `task_dem_rider_window`, `rider_encode_dbf_diag` |
| Lemma 10: demand at the offset `k − 1` | `bin_dbf_offset_eq` |
| Lemmas 11 and 12: demand and feasibility of good bins | `good_bin_dbf_closed`, `good_bin_feasible` |
| Theorems 8 and 9: soundness, completeness | `rider_sound`, `rider_complete` |
| Theorem 10 (Lemma 1) | `pedf_rider_correct`; number of tasks `rider_encode_size`; EDF schedules `pedf_edf_strict_iff_feasible` (`edf_strict.v`) |
| **Strong hardness of PARTITIONED-SCP (Appendix B.5.2)** | |
| Lemma 13: cliques are collisions | `vscp_has_kclique`, `ggc_iff_partitioned_scp` (`partitioned_scp.v`) |
| Lemma 14: compatibility over a prime pool | `compat_iff_shared_eq` (`residue_compat.v`) |
| Lemma 15: counting rule | `budget0_rule` (`budget0_rule.v`) |
| Corollary 4(a): forcing | `miss1_forces`, `missEmpty_excludes` (`budget0_rule.v`) |
| Lemma 16: must-equal gadget | `eq_gadget`, `eq_gadget_complete` (`gadgets.v`) |
| Lemma 17: pair-splitting gadget | `pair_gadget`, `pair_gadget_unique` (`gadgets.v`) |
| Preprocessing | `psi`, `pad`, `sigma2_yes_unsat` (`source.v`) |
| Table 1: the graph `G_Φ` | `intended`, `budget0_intended` (`graph.v`) |
| Table 2 and Lemma 18: realization | `pool_names`, `realization`, `av_lt`, `pool_names_card` (`pool.v`) |
| Lemma 19: inventory of free cliques | `inventory` (`inventory.v`) |
| Lemma 20(a) to (d): forced placements; the count in (a) is not stated separately | `anchors_split`, `pairs_split`, `helper_colour`, `literal_colour` (`forced.v`) |
| Lemma 21(a), (b): literal cliques | `literal_rule`, `helper_rule` (`colouring.v`) |
| Proposition 1 | `colouring_iff` (`colouring.v`) |
| Lemma 22 (size), with weaker bounds | `NV_size`, `pool_size_le`, `bv_poly` (`pool.v`), `NV_le_src_size`, `bv_le_mod_bound` (`main_theorems.v`) |
| Theorem 11 (Theorem 2) | `pscp_main`; separately (i) `strong_pscp_hard`, (ii) `strong_pscp_hard_poly`, (iii) `encodeA_wf`, `kk_gt1`, `K_le_size_encodeA` |
| Prime supply from `π(2n²) ≥ 2n` | `supply_ok_of_density` (`density.v`), `pr_ex_spec_of_density` (`main_theorems.v`) |
| **The main theorem (Appendix B.5.5)** | |
| Blocker tasks | `blocker_pad_correct` (`fixed_m.v`) |
| Theorem 12 (Theorem 1), hardness | `pedf_main`; separately the `strict` and `edf_syn` theorems above |

### Notation

| Paper | Rocq |
|---|---|
| `n_x` in the main text; `p`, `q` in the appendix, before padding | `nx`, `ny` |
| `M`, the number of clauses after padding | `MM nx ny phi` |
| `n_Π` in the main text; `x` in the appendix | `xx nx ny phi` |
| `k` | `kk nx ny phi` |
| `π_i`, `π'_i`; the sets `Π`, `Π'` | `pi_v`, `rho_v`; comments write `Ρ` for `Π'` |
| `γ_j^0`, `γ_j^1` | `gam_v j false`, `gam_v j true` |
| `miss(w)`, `Π₀` | `missv`, `Pi0` |
| the anchors `𝒦`; free vertex | `Anch`; "non-anchor" in comments |
| helper `h_γ`; literal vertex `L_{t,ℓ}` | `help_v`, `lit_v` |
| gadget `G(a, b, 1)` in the main text; block in the appendix | `block` |
| block length `Λ`; calibration `s` | `s`, equal to `size A` |
| riders, blockers | `Task 1 s s`, `Task 1 1 1` |

Rocq counts from 0 where the paper counts from 1.

### Where the two differ

- **Primes.** The paper assigns the first `N` odd primes. The Rocq theorems hold for every assignment
  that satisfies the stated bounds, and the explicit one starts at the largest lower bound. Here `N`
  counts only the primes that an instance uses, and the modulus bound is `(2N²)⁷`, as in Section 4 of
  the paper. Lemma 22 states a sharper bound and an exact count of the congruences; neither is
  formalized. In the other direction, the bounds here do not depend on the number of universal variables.
- **Residues.** The paper computes each residue with the Chinese remainder theorem. `av` in `pool.v`
  defines it by a linear search below the modulus. The proofs use only that the value satisfies the
  congruences and is less than the modulus (`av_realizes`, `av_lt`).
- **Literals.** `dnf_wf` allows repeated literals, as long as at most three are distinct.

## What is proved and what is cited

**Proved in Rocq**, without axioms: every statement in the table [above](#from-the-paper-to-rocq), down
to Prosa's definitions of arrival sequences, the EDF schedule and deadlines. Also that both answers
occur: `pedf_main_yes` and `pedf_main_no` give, for every `m ≥ 2`, a schedulable instance from a true
formula and an unschedulable one from a false formula.

**Cited:**

1. *A bound on the density of primes*, used only for the size of the instance. The premise
   `density_hyp`, `π(2n²) ≥ 2n` for `n ≥ 2`, is checked by computation for `n ≤ 50` and follows for
   `n ≥ 3` from Theorem 3 of Rosser and Schoenfeld (Illinois J. Math. 6, 1962) and its corollary:
   `p_{2n} < 2n(ln 2n + ln ln 2n) ≤ 2n²`. The correctness of the reduction does not depend on it, but
   the hardness of partitioned EDF does: the constructed system has `Σ bᵢ + |A| + (m − 2)` tasks, which is
   polynomial only if the moduli `bᵢ` are.
2. *Σ₂ᵖ-completeness of the source problem*, true formulas `∃x ∀y φ` with `φ` in 3-DNF (Stockmeyer 1976,
   Theorem 4.1; Wrathall 1976).
3. *Polynomial running time of the reduction.* No cost model is formalized, so no Rocq statement mentions
   time. [`running-time.md`](running-time.md) gives the argument.

**On paper only:** membership in Σ₂ᵖ (Proposition 2 of the paper). For one processor, the bound on the
horizon and its bit length are proved in `witness_horizon.v` and `poly_bitlen.v`.

**Limits:**

- The link between the demand criterion and Prosa's schedules is proved for unit-cost tasks only. The
  translation into Prosa (`cenc`) gives every task cost 1, so `pedf_edf_schedulable`, `pedf_edf_strict`
  and `pedf_edf_syn` describe a task system only if its costs are 1. Every constructed system satisfies
  this. `pedf_edf_schedulable_needs_unit_cost` shows that the condition is needed.
- Prosa's EDF scheduler breaks deadline ties in a fixed way. That every other tie-breaking rule also
  meets all deadlines is not formalized.
- Arbitrary deadlines, release offsets, non-identical processors and semi-partitioned scheduling are not
  covered. Time is discrete.
- The reduction is not meant to be run. With the linear search in `av`, even small formulas are out of
  reach.

## Files

`theories/uniprocessor/`: one processor, after Ekberg and Yi (ECRTS 2015).

| File | Contents |
|---|---|
| `demand_supply.v`, `necessity.v` | A demand above the interval length rules out every schedule |
| `scp_reduction.v` | The task model, the demand bound function, the block of a congruence, and the uniprocessor reduction from SIMULTANEOUS CONGRUENCES |
| `prosa_bridge.v` | The demand bound function is Prosa's |
| `realization.v` | The synchronous periodic release attains the demand bound function |
| `feasibility.v` | Under the demand criterion, Prosa's EDF schedule meets every deadline |
| `witness_horizon.v`, `poly_bitlen.v` | A horizon for the demand criterion, and its bit length |
| `hardness_end_to_end.v` | The uniprocessor reduction, over Prosa schedules |

`theories/transformation/`: from PARTITIONED-SCP to partitioned EDF.

| File | Contents |
|---|---|
| `pedf_rider_reduction.v` | The encoding with riders, for every number of processors |
| `partitioned_scp.v` | PARTITIONED-SCP as a graph colouring problem |
| `pscp_crt.v` | The generalized Chinese remainder theorem |
| `pscp_link.v` | SCP over sets of vertices and over lists of congruences |
| `pscp_construction.v`, `partitioned_scp_complete.v` | The reduction of Ekberg and Baruah (RTSS 2021) to PARTITIONED-SCP, with exponential moduli |
| `pedf_sigma2_capstone.v` | Two formulations of PARTITIONED-SCP agree (used below); the RTSS 2021 reduction composed with the encoding |

The theorems of `pscp_construction.v` and `partitioned_scp_complete.v`, and §3 of
`pedf_sigma2_capstone.v`, are not used in the main theorems. They show what the earlier construction
gives: an equivalence of instances, whose size is exponential.

`theories/strong_pscp/`: from ∃∀-3-DNF to PARTITIONED-SCP with polynomially bounded moduli, and the main
theorems.

| File | Contents |
|---|---|
| `budget0_rule.v` | The counting rule |
| `gadgets.v` | The must-equal and pair-splitting gadgets |
| `residue_compat.v` | Compatibility of congruences over a pool of primes |
| `source.v` | The source problem and its preprocessing |
| `graph.v` | The graph `G_Φ`, as a relation that computes |
| `pool.v` | The congruences, the realization lemma, and the sizes |
| `inventory.v` | The cliques of non-anchor vertices |
| `forced.v` | What a valid colouring looks like |
| `colouring.v` | The graph has a valid colouring iff the formula is true |
| `hardness.v` | Correctness, for PARTITIONED-SCP and for the demand criterion |
| `supply.v` | The premises on the primes can be satisfied; both answers occur |
| `schedulability.v` | From the demand criterion to feasibility of each part in Prosa |
| `edf_strict.v` | From feasibility to Prosa's EDF schedule |
| `density.v` | The bound on the primes from `density_hyp` |
| `witness_nx1.v` | A true and a false formula with an existential variable |
| `fixed_m.v` | Every fixed `m ≥ 2` |
| `edf_syn.v` | Synchronous periodic tasks, and Prosa's EDF schedule for every fixed `m ≥ 2` |
| `main_theorems.v` | The main theorems |
