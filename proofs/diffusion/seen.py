"""Was this theorem in the training data of the sketch models?

    from seen import look, seen
    seen(problem)   # True if either side, with these hypotheses, is a training start
    look(problem)   # the details
    python3 seen.py # the theorems of experiments/famous_theorems/inner.py

"Same" means equal after renaming a, b, p, and after writing a hypothesis
the other way round (b.a = 0 for a.b = 0, or its two sides swapped). Other
rewritings, such as |b|^2 + |a|^2 + 0 for |a|^2 + |b|^2, are not noticed.
"""
import itertools
import pickle
from collections import defaultdict
from functools import lru_cache

from sketch import EXP
from problems import PROBLEMS, canonical, rename


@lru_cache(None)
def training():
    data = pickle.load(open(EXP / "data" / "train.pkl", "rb"))
    pairs = {canonical(s, h) for s, h in {(p[0], tuple(h)) for h, p in data}}
    bare = {canonical(s, []) for s in {p[0] for _, p in data}}
    goals = {canonical(p[-1], h) for h, p in data}
    whole = {canonical(("=", p[0], p[-1]), h) for h, p in data}
    inner = {canonical(x, h) for h, p in data for x in p[1:-1]}
    return {"start": pairs, "goal": goals, "inner": inner, "bare": bare, "whole": whole}


@lru_cache(None)
def places():
    """(term, hypotheses) -> numbers of the training proofs passing through it."""
    at = defaultdict(set)
    for i, (h, p) in enumerate(pickle.load(open(EXP / "data" / "train.pkl", "rb"))):
        for x in p:
            at[x, tuple((l, r) for _, l, r in h)].add(i)
    return at


def proofs_through_both(s, t, ways):
    """How many training proofs contain both sides, so prove the theorem on the way."""
    at, found = places(), set()
    for q in itertools.permutations("abp"):
        m = dict(zip("abp", q))
        for h in ways:
            key = tuple((rename(l, m), rename(r, m)) for _, l, r in h)
            found |= at.get((rename(s, m), key), set()) & at.get((rename(t, m), key), set())
    return len(found)


def turned(t):
    return ("dot", t[2], t[1]) if t[0] == "dot" else t


def spellings(hyps):
    each = [[(n, x, y) for p, q in ((l, r), (r, l))
             for x in {p, turned(p)} for y in {q, turned(q)}] for n, l, r in hyps]
    return [list(h) for h in itertools.product(*each)]


def look(problem):
    _, hyps, s, t = problem
    data, ways = training(), spellings(hyps)

    def hit(term, where):
        return any(canonical(term, h) in data[where] for h in ways)
    out = {f"{side}_as_{where}": hit(term, where)
           for side, term in (("lhs", s), ("rhs", t)) for where in ("start", "goal", "inner")}
    for side, term in (("lhs", s), ("rhs", t)):
        out[f"{side}_as_start_any_hyp"] = canonical(term, []) in data["bare"]
    out["whole_theorem"] = hit(("=", s, t), "whole") or hit(("=", t, s), "whole")
    out["proofs_through_both"] = proofs_through_both(s, t, ways)
    return out


def seen(problem):
    d = look(problem)
    return d["lhs_as_start"] or d["rhs_as_start"]


if __name__ == "__main__":
    for p in PROBLEMS:
        print(p[0], "| seen:", seen(p))
        print("   ", ", ".join(f"{k}={v}" for k, v in look(p).items() if v) or "nothing")
