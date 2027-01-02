"""Re-check every proof of the curriculum with vectors and matrices only.

For each step: (1) the inner product of the formula's left side with the
current vector equals the number of symbols it needs, and places that must
hold the same thing do; (2) the step's matrix times the current vector is
the next vector. At the end (3) the last vector equals the goal's in every
coordinate, and the goal can be read back from it.

python3 check_vectors.py
"""
import json
import sys
from multiprocessing import Pool

import numpy as np

from common import HERE
from terms import positions, replace, subst, variables

sys.path.insert(0, str(HERE.parent / "pythagoras_vectors"))
sys.path.insert(0, str(HERE.parent / "vector_docking"))
from matrices import Piece, Space, unvec  # noqa: E402


def tup(x):
    return tuple(map(tup, x)) if isinstance(x, list) else x


def rows(name="curriculum"):
    """The saved run with lists turned back into terms."""
    out = json.load(open(HERE / "runs" / f"{name}.json"))
    fix = lambda q: [(tup(n), d, tuple(path), {k: tup(v) for k, v in s.items()}) for n, d, path, s in q]
    for r in out:
        if r["kind"] == "solved":
            r["rules"] = [tup(x) for x in r["rules"]]
            r["proof"] = fix(r["proof"])
            r["lemmas"] = [(tup(e), tup(s), tup(t), fix(q)) for e, s, t, q in r["lemmas"]]
        elif r["kind"] == "stock":
            r["l"], r["r"] = tup(r["l"]), tup(r["r"])
    return out


def chain(s, t, proof, rules):
    table = {n: (l, r) for n, l, r in rules}
    terms = [s]
    for n, d, path, sub in proof:
        l, r = table[n] if d == "->" else table[n][::-1]
        terms.append(replace(terms[-1], path, subst(r, sub)))
    sp = Space(terms + [t])
    start = x = sp.vector(s)
    product, size = np.eye(len(x), dtype=np.int64), len(x)
    for (n, d, path, sub), nxt in zip(proof, terms[1:]):
        l, r = table[n] if d == "->" else table[n][::-1]
        keys = {sp.axes[i]: 1 for i in np.nonzero(x)[0] if i}
        if not Piece("", l, r).fits(keys, path):
            return None
        M = sp.step(l, r, path, {v: sub[v] for v in variables(r) - variables(l)})
        x, product = M @ x, M @ product
        if (x != sp.vector(nxt)).any():
            return None
    goal = sp.vector(t)
    if (product @ start != goal).any() or unvec([sp.axes[i] for i in np.nonzero(x)[0] if i]) != t:
        return None
    return len(proof), size


def work(r):
    from common import load
    p = GOALS[r["id"]]
    rules, got = list(r["rules"]), []
    for e, s, t, q in r["lemmas"]:
        got.append(chain(s, t, q, rules))
        rules.append((e, *e))
    got.append(chain(p["s"], p["t"], r["proof"], rules))
    return got


if __name__ == "__main__":
    from common import load
    GOALS = {p["id"]: p for n in ("mathlib", "magma416") for p in load(n)}
    todo = [r for r in rows() if r["kind"] == "solved"]
    with Pool(4) as pool:
        res = pool.map(work, todo, 8)
    # A stock formula must be literally a theorem proved earlier in the list.
    proved, bad = {}, 0
    for r in rows():
        if r["kind"] == "solved":
            proved[r["id"], None] = GOALS[r["id"]]["s"], GOALS[r["id"]]["t"]
            proved.update({(r["id"], k): x[1:3] for k, x in enumerate(r["lemmas"])})
        elif r["kind"] == "stock":
            as_const = {v: ("c_" + v.removeprefix("v_"),) for v in variables(r["l"]) | variables(r["r"])}
            bad += (subst(r["l"], as_const), subst(r["r"], as_const)) != proved.get((r["of"], r["lemma"]))
    print("stock formulas that are not proved theorems:", bad)
    flat = [x for g in res for x in g]
    good = [x for x in flat if x]
    print(f"theorems {len(todo)}, all chains pass: {sum(all(g) for g in res)}")
    print(f"proofs (with intermediate theorems) {len(flat)}, pass {len(good)}, steps {sum(x[0] for x in good)},",
          f"matrix size up to {max(x[1] for x in good)}")
