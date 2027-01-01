# Partitioned EDF schedulability: Rocq proof

This is the Rocq development for the paper

> S. Baruah, P. Ekberg, N. Fisher, C. Harbourne and B. C. Ward. *AI-assisted Proof Discovery in
> Real-Time Scheduling: Partitioned EDF Schedulability is Σ₂ᵖ-complete.*

**This repository is AI-generated.** AI agents wrote the Rocq definitions, statements and proofs, the
Python scripts and the documentation. Rocq checks the proofs. It cannot check that the definitions and
statements say what the paper means, so read those critically.

## What is proved

The reduction from true `∃x ∀y φ` formulas, with `φ` in 3-DNF, to partitioned EDF schedulability is
correct for every fixed number of processors `m ≥ 2`, for constrained-deadline sporadic and synchronous
periodic tasks. The main theorems are in
[`main_theorems.v`](theories/strong_pscp/main_theorems.v): `pedf_main` for partitioned EDF and
`pscp_main` for the intermediate problem PARTITIONED-SCP.

Not proved in Rocq: the Σ₂ᵖ-completeness of the source problem, a bound on the density of primes (needed
for the polynomial size of the instance), the polynomial running time of the reduction, and membership in
Σ₂ᵖ. The first two are cited, and the last two are argued on paper. So the completeness theorem itself is
not machine-checked.

[`docs/guide.md`](docs/guide.md) explains the statements and maps the paper's lemmas to the Rocq files.

## Building

This needs [opam](https://opam.ocaml.org) 2.1 or later. It uses Rocq 9.2, MathComp 2.6 and
[Prosa](https://prosa.mpi-sws.org) 0.7.

```sh
make setup          # creates a local opam switch in ./_opam
eval $(opam env)
make check          # compiles everything and checks that no axioms are used
```

## License

[BSD 2-Clause](LICENSE)
