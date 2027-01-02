"""Check that cases are new, and that they make sense without division.

    python3 cases/check_new.py round1/test.json [round1/practice.json ...]

The first file is compared with the other files (default: every other
cases/round*/*.json), with itself, and with the theorems of experiment 5.
same   : equal after renaming a, b, p, swapping the two sides of an equation,
         reordering sums (also their brackets) and the two arguments of a dot.
near   : not the same, but equal after also flipping signs (a -> -a) and
         multiplying everything out. Only tested for cases with conditions,
         and only reported: the British flag theorem is "near" Pythagoras.
Made by the Claude agent of the cases department (사례부).
"""
import itertools
import sys
from collections import Counter

from load import files, load
from inner import PROBLEMS, is_vector


def flat(t, h):
    return [z for x in t[1:] for z in (flat(x, h) if x[0] == h else [x])]


def sort(t, m):
    """Rename by m, then sort every sum and every dot."""
    if t[0] in ("vadd", "+"):
        return (t[0], *sorted((sort(x, m) for x in flat(t, t[0])), key=repr))
    if t[0] == "dot":
        return ("dot", *sorted((sort(x, m) for x in t[1:]), key=repr))
    return (m.get(t[0], t[0]), *(sort(x, m) for x in t[1:]))


def key(problem):
    _, hyps, lhs, rhs = problem

    def eq(l, r, m):
        return tuple(sorted((sort(l, m), sort(r, m)), key=repr))
    return min(repr((sorted((eq(l, r, m) for _, l, r in hyps), key=repr), eq(lhs, rhs, m)))
               for q in itertools.permutations("abp") for m in [dict(zip("abp", q))])


def expand(t, m):
    """Multiply out. m: letter -> (letter, sign)."""
    h, *xs = t
    if h in m:
        return Counter({m[h][0]: m[h][1]})
    xs = [expand(x, m) for x in xs]
    out = Counter()
    if h == "dot":
        for (u, i), (v, j) in itertools.product(xs[0].items(), xs[1].items()):
            out["".join(sorted(u + v))] += i * j
    else:
        for x in xs:
            for u, i in x.items():
                out[u] += -i if h in ("neg", "vneg") else i
    return out


def gap(l, r, m):
    """Coefficients of left - right."""
    l, r = expand(l, m), expand(r, m)
    return {u: l[u] - r[u] for u in {*l, *r} if l[u] != r[u]}


def near(problem):
    _, hyps, lhs, rhs = problem

    def eq(l, r, m):
        g = gap(l, r, m)
        return min(tuple(sorted((u, s * i) for u, i in g.items())) for s in (1, -1))
    return min(repr((sorted(eq(l, r, m) for _, l, r in hyps), eq(lhs, rhs, m)))
               for q in itertools.permutations("abp")
               for s in itertools.product((1, -1), repeat=3)
               for m in [dict(zip("abp", zip(q, s)))])


def whole_numbers(problem):
    """Does the conclusion follow without halving anything? (conditions between numbers only)"""
    _, hyps, lhs, rhs = problem
    m = {x: (x, 1) for x in "abp"}
    assert not any(is_vector(x) for _, l, r in hyps for x in (l, r)) and not is_vector(lhs)
    gs, goal = [gap(l, r, m) for _, l, r in hyps], gap(lhs, rhs, m)
    letters = {u for g in (*gs, goal) for u in g}
    return any(all(sum(c * g.get(u, 0) for c, g in zip(cs, gs)) == goal.get(u, 0) for u in letters)
               for cs in itertools.product(range(-4, 5), repeat=len(gs)))


def clashes(problem, others):
    return [(kind, o[0]) for o in others for kind in
            (["same"] if key(o) == key(problem) else
             ["near"] if problem[1] and near(o) == near(problem) else [])]


if __name__ == "__main__":
    new, *old = sys.argv[1:] or ["round1/test.json"]
    old = old or [f for f in files() if f != new]
    others, bad = [*PROBLEMS, *(p for f in old for p in load(f))], 0
    print("compared with experiment 5,", ", ".join(old))
    for p in load(new):
        found = clashes(p, others)
        others.append(p)
        same = any(kind == "same" for kind, _ in found)
        bad += same
        print("FAIL" if same else "new ", p[0], found or "")
    sys.exit(bool(bad))
