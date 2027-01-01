"""Compare the graph defined in theories/strong_pscp/graph.v with construction.py.

For each formula, Rocq evaluates the parameters, the list of vertices, the miss
sets and the adjacency matrix.  They are compared entry by entry with those of
construction.py.  The script also checks that the congruences of construction.py
realize its graph, and that five deliberate errors are detected.

Build the development first (make), then run

    python3 validation/validate.py [--jobs N]

with rocq on the PATH.
"""
import argparse
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from construction import Construction, compatible
from formulas import edge_cases, suites

ROOT = Path(__file__).resolve().parent.parent
CHUNK = 30

PRELUDE = r'''
From mathcomp Require Import boot order.
From Stdlib Require Import String Ascii.
From PartitionedEDF.strong_pscp Require Import source graph.
Set Printing Width 10000000.
Set Printing Depth 10000000.

Definition code (v : vkind) : nat * nat * nat * nat :=
  match v with
  | KPi i => (0, i, 0, 0)               | KRho i => (1, i, 0, 0)
  | KGam j b => (2, j, b : nat, 0)      | KEqZ s i e => (3, s : nat, i, e : nat)
  | KEqY s i => (4, s : nat, i, 0)      | KPz j b => (5, j, b : nat, 0)
  | KPw j b => (6, j, b : nat, 0)       | KPwt j b => (7, j, b : nat, 0)
  | KHelp j b => (8, j, b : nat, 0)     | KLit t s => (9, t, s, 0)
  end.

Fixpoint row (r : seq bool) : string :=
  if r is b :: r' then String (if b then "1" else "0")%char (row r') else EmptyString.
Definition matrix (m : seq (seq bool)) : string :=
  foldr (fun r s => append (row r) (String ";"%char s)) EmptyString m.
Definition table nx ny phi (e : nat -> nat -> bool) : string :=
  matrix [seq [seq e i j | j <- iota 0 (NV nx ny phi)] | i <- iota 0 (NV nx ny phi)].

(* The defining conditions of [missv]. *)
Definition miss nx ny phi i j : bool :=
  anch_k (vkn nx ny phi j) && missk nx ny phi (vkn nx ny phi i) (vkn nx ny phi j).

(* Wrong miss sets, to test the comparison: the first anchor is left out. *)
Definition wrong_miss nx ny phi i j : bool := (j != 0) && miss nx ny phi i j.

(* A wrong relation, to test the comparison: additional edges inside the
   pair-splitting gadgets. *)
Definition wrong nx ny phi i j : bool :=
  (i != j) && (intended_n nx ny phi i j ||
  match vkn nx ny phi i, vkn nx ny phi j with
  | KPw a _, KPwt b _ | KPwt a _, KPw b _ => a == b
  | _, _ => false
  end).
'''


def rocq_formula(f, flip=True):
    def literal(v, neg):
        return f"({v}, {'true' if neg != flip else 'false'})"
    return "[:: " + "; ".join("[:: " + "; ".join(literal(*l) for l in t) + "]"
                              for t in f.terms) + "]" if f.terms else "[::]"


def code(v):
    """The Rocq constructor and indices (from 0) of a vertex of construction.py."""
    if v[0] in ("pi", "rho"):
        return (("pi", "rho").index(v[0]), v[1] - 1, 0, 0)
    if v[0] == "gamma":
        return (2, v[1] - 1, v[2], 0)
    if v[0] == "eq":
        chain = ("pi", "rho").index(v[1])
        return (4, chain, v[2] - 1, 0) if v[3] == "y" else \
               (3, chain, v[2] - 1, int(v[3] == "zv"))
    if v[0] == "pair":
        return (5 + "zwv".index(v[2][0]), v[1] - 1, int(v[2].endswith("'")), 0)
    if v[0] == "helper":
        return (8, v[1] - 1, v[2], 0)
    return (9, v[1] - 1, v[2], 0)


def expected(f):
    c = Construction(f)
    V = c.vertices
    adj = [[u != v and c.adjacent(u, v) for v in V] for u in V]
    miss = [[v in c.miss(u) for v in V] for u in V]
    return dict(params=[len(V), c.M, c.x, c.k, c.t0 - 1],
                vertices=[code(v) for v in V], miss=miss, adj=adj), c


def run_rocq(formulas, relation="adj_matrix_off", miss="miss", flip=True):
    """Evaluate the Rocq definitions on the formulas."""
    lines = [PRELUDE]
    for i, f in enumerate(formulas):
        a = f"{f.nx} {f.ny} phi{i}"
        adj = f"matrix (adj_matrix_off {a})" if relation == "adj_matrix_off" \
            else f"table {a} ({relation} {a})"
        lines += [f"Definition phi{i} : dnf := {rocq_formula(f, flip)}.",
                  f"Eval vm_compute in (NV {a}, MM {a}, xx {a}, kk {a}, t0idx phi{i}).",
                  f"Eval vm_compute in [seq code v | v <- vlist {a}].",
                  f"Eval vm_compute in table {a} ({miss} {a}).",
                  f"Eval vm_compute in {adj}."]
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "probe.v"
        path.write_text("\n".join(lines))
        r = subprocess.run(["rocq", "compile", "-q", "-w", "none", "-Q", str(ROOT / "theories"),
                            "PartitionedEDF", str(path)], capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"rocq compile failed:\n{r.stdout[-2000:]}\n{r.stderr[-2000:]}")
    values = re.findall(r"^     = (.*?)^     : ", r.stdout, flags=re.S | re.M)
    assert len(values) == 4 * len(formulas), (len(values), len(formulas))

    def numbers(s):
        return [int(n) for n in re.findall(r"\d+", s)]

    def bits(s):
        return [[ch == "1" for ch in r] for r in re.findall("[01]+", s)]
    out = []
    for i in range(0, len(values), 4):
        p, v, m, a = values[i:i + 4]
        v = numbers(v)
        out.append(dict(params=numbers(p), miss=bits(m), adj=bits(a),
                        vertices=[tuple(v[j:j + 4]) for j in range(0, len(v), 4)]))
    return out


def mismatches(want, got):
    """The number of entries in which two results differ."""
    n = len(want["vertices"])
    if got["params"][0] != n or any(len(got[k]) != n for k in ("vertices", "miss", "adj")):
        return n * n
    bad = sum(a != b for k in ("params", "vertices") for a, b in zip(want[k], got[k]))
    for k in ("miss", "adj"):
        for r, s in zip(want[k], got[k]):
            assert len(r) == len(s) == n
            bad += sum(a != b for a, b in zip(r, s))
    return bad


def compare(pool, formulas, wants, **options):
    chunks = [formulas[i:i + CHUNK] for i in range(0, len(formulas), CHUNK)]
    got = [r for rs in pool.map(lambda c: run_rocq(c, **options), chunks) for r in rs]
    return sum(mismatches(w, g) for w, g in zip(wants, got, strict=True))


def flip_entry(want):
    adj = [list(r) for r in want["adj"]]
    adj[3][7] = not adj[3][7]
    return {**want, "adj": adj}


def swap_vertices(want):
    V = list(want["vertices"])
    V[2], V[5] = V[5], V[2]
    return {**want, "vertices": V}


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--jobs", type=int, default=4, help="parallel rocq processes")
    jobs = parser.parse_args().jobs
    total = [0, 0, 0]

    def check(pool, name, formulas):
        """Compare one suite; return the expected results and the counts."""
        wants = []
        for f in formulas:
            want, c = expected(f)
            wants.append(want)
            A = c.congruences()
            realized = [[i != j and compatible(a, b) for j, b in enumerate(A)]
                        for i, a in enumerate(A)]
            if realized != want["adj"]:
                sys.exit(f"the congruences do not realize the graph of {f}")
        pairs = sum(len(w["adj"]) ** 2 for w in wants)
        bad = compare(pool, formulas, wants)
        print(f"{name:10} {len(formulas):4} formulas {pairs:9,} vertex pairs "
              f"{bad} mismatches", flush=True)
        return wants, (len(formulas), pairs, bad)

    with ThreadPoolExecutor(jobs) as pool:
        for name, formulas in suites().items():
            wants, counts = check(pool, name, formulas)
            total = [a + b for a, b in zip(total, counts)]
            if name == "handmade":
                small = (formulas, wants)
        print(f"{'total':10} {total[0]:4} formulas {total[1]:9,} vertex pairs "
              f"{total[2]} mismatches")
        _, edge = check(pool, "edge cases", edge_cases())
        ok = total[2] == 0 and edge[2] == 0

        print("deliberate errors (each must give mismatches):")
        formulas, wants = small
        # Entry (3, 7) exists in every graph with at least 8 vertices.
        big = [(f, w) for f, w in zip(formulas, wants) if len(w["vertices"]) > 7]
        fs, ws = [f for f, _ in big], [w for _, w in big]
        errors = {
            "one adjacency flipped": compare(pool, fs, [flip_entry(w) for w in ws]),
            "two vertices swapped": compare(pool, fs, [swap_vertices(w) for w in ws]),
            "wrong edges in graph.v": compare(pool, fs, ws, relation="wrong"),
            "wrong miss sets in Rocq": compare(pool, fs, ws, miss="wrong_miss"),
            "pins not negated": compare(pool, fs, ws, flip=False),
        }
        for name, bad in errors.items():
            print(f"  {name:24} {bad} mismatches")
            ok = ok and bad > 0
    print("OK" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
