# Validation of the graph

The theorems depend on the definition of the graph in
[`graph.v`](../theories/strong_pscp/graph.v), which transcribes the vertices, miss sets and adjacencies of
Section B.5.2 of the paper. This directory compares that definition with an independent implementation in
Python. The comparison is not part of the proof.

- `construction.py`: the graph and the congruences, written from the paper.
- `formulas.py`: 971 formulas, some written by hand and the others generated with fixed seeds. They are not
  all different: 760 are distinct. Eight more cover empty terms and formulas without variables.
- `validate.py`: evaluates the Rocq definitions on each formula and compares the results entry by entry:
  the parameters, the order of the vertices, the miss sets, and the adjacency of every ordered pair of
  vertices. It also checks that the congruences of `construction.py` realize its graph. Finally it
  introduces five errors, one at a time, and confirms that the comparison detects each. Two of them change the
  expected values, and three change what Rocq evaluates.

After building the development, run from the root of the repository

```sh
make validate
```

This needs Python 3.10 or later and no other packages. It takes about 25 minutes of CPU time, spread over
`JOBS` processes (default 4). The expected output is

```
handmade     23 formulas    23,699 vertex pairs 0 mismatches
small       520 formulas   826,923 vertex pairs 0 mismatches
large       200 formulas 1,173,848 vertex pairs 0 mismatches
varied      228 formulas 1,365,565 vertex pairs 0 mismatches
total       971 formulas 3,390,035 vertex pairs 0 mismatches
edge cases    8 formulas     3,742 vertex pairs 0 mismatches
deliberate errors (each must give mismatches):
  one adjacency flipped    21 mismatches
  two vertices swapped     42 mismatches
  wrong edges in graph.v   200 mismatches
  wrong miss sets in Rocq  208 mismatches
  pins not negated         204 mismatches
OK
```

The 971 formulas are those of the comparison that the paper reports. The eight edge cases are additional.
