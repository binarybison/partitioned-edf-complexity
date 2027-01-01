"""Formulas exists x forall y phi, with phi in 3-DNF, used by validate.py.

A literal is a pair (v, neg): variable v, negated if neg is true.  Variables
0 .. nx-1 are existential and nx .. nx+ny-1 universal.
"""
import random
from typing import NamedTuple, Tuple

Literal = Tuple[int, bool]


class Formula(NamedTuple):
    nx: int
    ny: int
    terms: Tuple[Tuple[Literal, ...], ...]


def is_true(f):
    """Decide exists x forall y phi by brute force."""
    def phi(bits):
        return any(all(((bits >> v) & 1) != neg for v, neg in t) for t in f.terms)
    return any(all(phi(x | (y << f.nx)) for y in range(1 << f.ny))
               for x in range(1 << f.nx))


def random_formula(rng, nx, ny, size):
    terms = []
    for _ in range(size):
        width = rng.randint(1, min(3, nx + ny))
        variables = rng.sample(range(nx + ny), width)
        terms.append(tuple((v, bool(rng.getrandbits(1))) for v in variables))
    return Formula(nx, ny, tuple(terms))


def balanced_formula(rng, nx, ny, size, want):
    """A random formula with truth value `want`, if 300 attempts find one."""
    f = random_formula(rng, nx, ny, size)
    for _ in range(300):
        if is_true(f) == want:
            return f
        f = random_formula(rng, nx, ny, size)
    return f


def sampled(shapes, count=40, seed=2026):
    """`count` formulas of each shape (nx, ny, number of terms), half of them true."""
    out = []
    for nx, ny, size in shapes:
        rng = random.Random(seed * 1000 + nx * 100 + ny * 10 + size)
        for i in range(count):
            out.append(balanced_formula(rng, nx, ny, size, want=(i % 2 == 0)))
    return out


SMALL_SHAPES = [(0, 1, 1), (0, 1, 2), (0, 2, 3), (1, 1, 1), (1, 1, 2), (1, 2, 2),
                (2, 1, 2), (2, 2, 2), (1, 2, 3), (2, 2, 3), (2, 3, 3), (3, 2, 3),
                (3, 3, 4)]
LARGE_SHAPES = [(2, 2, 3), (3, 3, 4), (3, 3, 5), (4, 3, 5), (4, 4, 6)]


def handmade():
    """Small formulas that exercise special cases of the construction."""
    P, N = False, True          # positive and negated literal
    F = Formula
    return [
        # no existential variable
        F(0, 1, (((0, P),),)),
        F(0, 1, (((0, P),), ((0, N),))),
        F(0, 2, (((0, P), (1, P)), ((0, N), (1, N)))),
        F(0, 1, ()),
        F(0, 3, (((0, P), (1, P)), ((0, N), (2, P)), ((1, N), (2, N)))),
        # no universal variable
        F(1, 0, (((0, P),),)),
        F(1, 0, (((0, P), (0, N)),)),
        # a term with existential literals only
        F(2, 1, (((0, P), (1, P)), ((2, P),))),
        # existential literals shared by several terms
        F(1, 1, (((0, P), (1, P)), ((0, P), (1, N)))),
        F(1, 1, (((0, N), (1, P)), ((0, N), (1, N)))),
        F(1, 1, (((0, N), (1, P)), ((0, N), (1, N)))),  # twice, as in the paper's count
        F(1, 2, (((0, P), (1, P)), ((0, P), (2, P)), ((0, P), (1, N), (2, N)))),
        # contradictory terms
        F(1, 1, (((1, P), (1, N)),)),
        F(1, 1, (((1, P), (1, N)), ((0, P),))),
        # true for exactly one assignment to x, or for all, or for none
        F(2, 1, (((0, P), (1, N)),)),
        F(3, 1, (((0, P), (1, N), (2, P)),)),
        F(2, 1, (((2, P),), ((2, N),))),
        F(1, 1, (((0, P), (1, P)), ((0, N), (1, P)))),
        F(1, 1, (((0, P), (1, P)), ((0, N), (1, N)))),
        F(2, 1, (((0, P), (1, N), (2, P)), ((0, P), (1, N), (2, N)))),
        # mixed
        F(2, 2, (((0, P), (2, P)), ((1, N), (3, P)), ((2, N), (3, N)),
                 ((0, N), (1, P)))),
        # a duplicate literal
        F(1, 1, (((0, P), (0, P), (1, P)),)),
        # a single term
        F(1, 1, (((0, N),),)),
    ]


def varied(seed=20260902):
    """Shapes at the extremes of the parameters, with repeated literals."""
    rng = random.Random(seed)
    shapes = [(0, 1, 1), (0, 3, 1), (1, 1, 5), (1, 4, 7), (2, 1, 1), (2, 1, 7),
              (3, 1, 1), (3, 1, 8), (4, 1, 2), (4, 2, 8), (5, 1, 1), (5, 2, 6),
              (2, 4, 4), (3, 3, 6), (1, 5, 3), (4, 4, 4), (5, 3, 7), (0, 5, 6)]
    out = []
    for nx, ny, size in shapes:
        for i in range(12):
            repeat = i % 3 == 0
            terms = []
            for _ in range(size):
                width = rng.randint(1, min(3, nx + ny))
                variables = rng.sample(range(nx + ny), width)
                t = [(v, bool(rng.getrandbits(1))) for v in variables]
                if repeat and rng.random() < 0.5 and len(t) < 3:
                    t.append(t[rng.randrange(len(t))])
                if repeat and rng.random() < 0.3 and len(t) < 3:
                    v, neg = t[rng.randrange(len(t))]
                    t.append((v, not neg))
                terms.append(tuple(t))
            out.append(Formula(nx, ny, tuple(terms)))
    P, N = False, True
    out += [
        Formula(3, 1, ()),
        Formula(3, 0, (((0, P),), ((1, N),), ((2, P), (0, N)))),
        Formula(2, 2, (((0, P), (2, P)), ((0, P), (3, N)))),
        Formula(2, 2, (((0, P), (2, P)), ((0, N), (3, P)))),
        Formula(1, 2, (((1, P), (0, P)), ((1, N), (2, P)))),
        Formula(1, 1, (((0, P), (0, P), (0, P)),)),
        Formula(2, 1, (((0, P), (0, N), (2, P)),)),
        Formula(1, 2, (((1, P), (1, N), (0, P)),)),
        Formula(2, 2, tuple(((v, b),) for v in range(4) for b in (P, N))),
        Formula(6, 1, (((0, P),),)),
        Formula(1, 2, tuple(((0, bool(i % 2)), (1 + i % 2, bool(i % 3)))
                            for i in range(9))),
        Formula(0, 3, tuple(((i % 3, bool(i % 2)),) for i in range(7))),
    ]
    return out


def edge_cases():
    """Empty terms, and formulas without variables.  Not among the paper's 971."""
    P, N = False, True
    F = Formula
    return [
        F(0, 0, ()),
        F(0, 0, ((),)),
        F(0, 0, ((), ())),
        F(1, 0, ()),
        F(0, 1, ((),)),
        F(1, 1, ((), ((0, P),))),
        F(1, 1, (((0, N), (1, P)), ())),
        F(2, 1, (((0, P), (2, N)), (), ((1, N),))),
    ]


def suites():
    return {"handmade": handmade(), "small": sampled(SMALL_SHAPES),
            "large": sampled(LARGE_SHAPES), "varied": varied()}
