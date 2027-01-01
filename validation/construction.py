"""The graph and the congruences of Section B.5.2, written from the paper.

This implementation is independent of the Rocq development.  validate.py
compares the two.  Vertices are tuples:

  ("pi", i), ("rho", i)        anchors of the two chains, 1 <= i <= x
                               (the paper writes pi'_i for rho_i)
  ("gamma", j, b)              variable anchors, 1 <= j <= p
  ("eq", chain, i, role)       must-equal gadget on anchors i and i+1 of the
                               chain "pi" or "rho"; role "zu", "y" or "zv"
  ("pair", j, role)            pair-splitting gadget of variable j; role "z",
                               "z'", "w", "w'", "v", "v'" (v is w-tilde)
  ("helper", j, b)             helper of gamma_j^b
  ("literal", t, slot)         literal `slot` of clause t, 1 <= t <= M
"""
from math import gcd

EQ_EDGES = {frozenset(e) for e in (("zu", "y"), ("y", "zv"))}
PAIR_EDGES = {frozenset(e) for e in (("w", "w'"), ("v", "v'"), ("w", "z"),
                                     ("v", "z"), ("w'", "z'"), ("v'", "z'"))}


class Construction:
    def __init__(self, f):
        p = f.nx
        # psi := not phi.  A literal (v, neg) of phi becomes (v, pin) with
        # pin = neg: the value of v that makes the negated literal true.
        clauses = [list(dict.fromkeys((v, int(neg)) for v, neg in t)) for t in f.terms]
        self.t0 = len(clauses) + 1
        fresh = f.nx + f.ny
        while len(clauses) < max(self.t0, 2):
            clauses.append([(fresh, 0), (fresh, 1)])
            fresh += 1
        self.clauses, self.nvars = clauses, fresh
        self.p, self.M = p, len(clauses)
        self.x = max(self.M - 1, p + 1)
        self.k = self.x + p + 1

        V = [("pi", i) for i in range(1, self.x + 1)]
        V += [("rho", i) for i in range(1, self.x + 1)]
        V += [("gamma", j, b) for j in range(1, p + 1) for b in (0, 1)]
        V += [("eq", chain, i, role) for chain in ("pi", "rho")
              for i in range(1, self.x) for role in ("zu", "y", "zv")]
        V += [("pair", j, role) for j in range(1, p + 1)
              for role in ("z", "z'", "w", "w'", "v", "v'")]
        V += [("helper", j, b) for j in range(1, p + 1) for b in (0, 1)]
        V += [("literal", t, s) for t, c in enumerate(clauses, 1) for s in range(len(c))]
        self.vertices = V
        self._miss = {v: self._miss_of(v) for v in V}

    def is_anchor(self, v):
        return v[0] in ("pi", "rho", "gamma")

    def literal(self, v):
        return self.clauses[v[1] - 1][v[2]]

    def miss(self, v):
        """The anchors that a vertex is not adjacent to."""
        return self._miss[v]

    def _miss_of(self, v):
        if self.is_anchor(v):
            return set()
        if v[0] == "eq":
            _, chain, i, role = v
            u, w = (chain, i), (chain, i + 1)
            return {"zu": {u}, "y": {u, w}, "zv": {w}}[role]
        if v[0] == "pair":
            _, j, role = v
            g = ("gamma", j, 1 if role.endswith("'") else 0)
            other = {"z": set(), "w": {("rho", 1)}, "v": {("pi", 1)}}[role[0]]
            return {g} | other
        if v[0] == "helper":
            return {("gamma", v[1], v[2])}
        var, pin = self.literal(v)
        out = {("pi", i) for i in range(1, self.M)}
        if var < self.p:
            out.add(("gamma", var + 1, 1 - pin))
        return out

    def adjacent(self, u, v):
        """Table 1, and the rule for anchors."""
        if self.is_anchor(u) and self.is_anchor(v):
            return True
        if self.is_anchor(u):
            return u not in self.miss(v)
        if self.is_anchor(v):
            return v not in self.miss(u)
        kinds = {u[0], v[0]}
        if kinds & {"eq", "pair"}:
            if u[:-1] != v[:-1]:
                return False
            edges = EQ_EDGES if u[0] == "eq" else PAIR_EDGES
            return frozenset((u[-1], v[-1])) in edges
        if kinds == {"helper"}:
            return False
        if kinds == {"helper", "literal"}:
            return (u if u[0] == "literal" else v)[1] != self.t0
        (x, a), (y, b) = self.literal(u), self.literal(v)
        return u[1] != v[1] and not (x == y and a != b)

    def congruences(self):
        """The congruences (a, b) of Table 2."""
        gadget_vertices = [v for v in self.vertices if v[0] in ("eq", "pair")]
        instances = dict.fromkeys(v[:-1] for v in gadget_vertices)
        number = {g: i for i, g in enumerate(instances, 1)}
        nonedges = [(u, v) for i, u in enumerate(gadget_vertices)
                    for v in gadget_vertices[i + 1:]
                    if u[:-1] == v[:-1] and not self.adjacent(u, v)]
        names = [("Q", t) for t in range(1, self.M + 1)]
        names += [("P", v) for v in self.vertices if self.is_anchor(v)] + ["P_Pi0"]
        names += [("V", v) for v in range(self.nvars)]
        names += [("S", e) for e in nonedges] + ["H", "T"]
        prime = dict(zip(["R"] + names, odd_primes(len(names) + 1)))

        out = []
        for v in self.vertices:
            pairs = [(1, prime["P", u]) for u in self.miss(v) if v[0] != "literal"]
            if self.is_anchor(v):
                pairs.append((0, prime["P", v]))
                if v[0] == "pi" and v[1] < self.M:
                    pairs.append((0, prime["P_Pi0"]))
            elif v[0] in ("eq", "pair"):
                pairs += [(1, prime["R"]), (number[v[:-1]], prime["T"])]
                pairs += [(0 if e[0] == v else 1, prime["S", e]) for e in nonedges if v in e]
            elif v[0] == "helper":
                pairs += [(0, prime["R"]), (2 * v[1] - 1 + v[2], prime["H"]),
                          (3, prime["Q", self.t0])]
            else:
                var, pin = self.literal(v)
                pairs += [(1, prime["P_Pi0"]), (v[2], prime["Q", v[1]]),
                          (pin, prime["V", var]), (0, prime["R"])]
                if var < self.p:
                    pairs.append((1, prime["P", ("gamma", var + 1, 1 - pin)]))
            assert len(pairs) <= 7 and all(r < q for r, q in pairs)
            out.append(crt(pairs))
        return out


def odd_primes(count):
    out, c = [], 3
    while len(out) < count:
        if all(c % q for q in out if q * q <= c):
            out.append(c)
        c += 2
    return out


def crt(pairs):
    a, b = 0, 1
    for r, q in pairs:
        assert gcd(b, q) == 1
        a += b * ((r - a) * pow(b, -1, q) % q)
        b *= q
    return a, b


def compatible(c, d):
    return (c[0] - d[0]) % gcd(c[1], d[1]) == 0
