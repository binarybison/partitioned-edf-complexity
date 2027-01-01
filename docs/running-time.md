# The reduction runs in polynomial time

No cost model is formalized in Rocq, so this argument is not machine-checked. It concerns the map that
takes a formula `phi` to the task system `pedf_instance nx ny phi pr m` for a fixed `m`, with the explicit
primes `pr_ex` of `supply.v`. The output sizes used below are proved (`pedf_main`).

## Sizes

Let `L = nx + ny + Σ_t (|t| + 1) + 2`, where `t` ranges over the terms of the formula. This is the size of the
formula up to a constant factor, and it also covers empty terms and the empty formula.

| Quantity | Rocq | Bound |
|---|---|---|
| clauses | `MM` | at most the number of terms plus 2 |
| parameter `x` | `xx = max(M − 1, nx + 1)` | `O(L)` |
| parameter `k` | `kk = x + nx + 1` | `O(L)` |
| vertices, and congruences | `NV` | `O(L)` (`NV_size`) |
| primes used | `pool_size` | at most `7·NV` (`pool_size_le`) |
| each modulus | `bv` | at most `(2·pool_size²)⁷` (`bv_poly`) |
| tasks | `size ts` | `Σ bᵢ + NV + (m − 2)` |

The bound on the moduli needs clause 5 of the prime supply, and therefore the cited prime-density bound.
Everything below depends on it: the number of tasks is polynomial only because the moduli are.

## Steps

1. **Preprocessing** (`psi`, `pad`, `clauses`). Negate the literals, merge duplicates in each term, and
   append one or two clauses. At most quadratic time.
2. **Vertices** (`vlist`). A concatenation of lists of total length `NV`.
3. **Names of the primes** (`pool_names`). At most seven (residue, name) pairs per vertex. Removing
   duplicates from the list of all names takes at most quadratic time.
4. **Primes** (`pr_ex`). The names receive the first primes of the window from `plo` to
   `2·pool_size²`. Trial division over the window takes time polynomial in `NV`. For names that do not
   occur in the instance, `pr_ex` is defined through Euclid's factorial construction, which is not
   polynomial. The map never evaluates it there.
5. **Congruences** (`av`, `bv`). The modulus is a product of at most seven primes. The residue is
   their Chinese-remainder combination, which the extended Euclidean algorithm computes in time polynomial
   in the bit length of the primes. The Rocq definition searches linearly below the modulus. That takes
   `O(NV¹⁴)` steps per congruence, with a large constant, which is also polynomial by the bound on the moduli, but not
   practical.
6. **Tasks** (`rider_encode`). Each congruence `(a, b)` gives `b` tasks with parameters computed by a
   constant number of arithmetic operations. Then `NV` riders and `m − 2` blocker tasks are appended.
   The number of tasks is at most `NV·(98·NV²)⁷ + NV + (m − 2)`.

All numbers have `O(log L)` bits. So the map runs in polynomial time. Since the values of all numbers in the
output, and not only their bit lengths, are polynomial in `L`, hardness holds in the strong sense.
