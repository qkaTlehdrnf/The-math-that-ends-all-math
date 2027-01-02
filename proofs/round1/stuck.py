"""Where did the unsolved cases stop?  Only watches; it proves nothing.

    python3 proofs/round1/stuck.py      # after run.py; writes stuck.json

The frozen method runs again with its step generator wrapped so that every kept
expression is also noted. The number of expressions made must equal the one in
results.json. For each attempt: the pair (one expression reached from each end)
that differs in the fewest summands. Order and grouping of sums, order inside a
dot product, and added zeros are ignored; 0 means "the same up to order".
A small number is not a partial proof.
Made by the Claude agent of the proving department (증명부).
"""
import json
from collections import Counter
from functools import lru_cache
from multiprocessing import Pool

import numpy as np

from run import ATTEMPTS, CASES, HERE, TOTAL, load
import round1
import sketch_search
from terms import show, size


@lru_cache(None)
def plain(t):
    """t with the differences that do not count removed."""
    if t[0] == "+":
        return ("sum",) + tuple(sorted(summands(t), key=repr))
    args = tuple(plain(x) for x in t[1:])
    return (t[0],) + (tuple(sorted(args, key=repr)) if t[0] == "dot" else args)


def summands(t):
    if t == ("0",):
        return []
    return summands(t[1]) + summands(t[2]) if t[0] == "+" else [plain(t)]


def watched(problem, setting, budget):
    _, _, s, t = problem
    limit, real = max(size(s), size(t)) + round1.SLACK, sketch_search.steps
    sides, opened = ({s: 0}, {t: 0}), [0, 0]      # expression -> steps from its end

    def steps(u, rules, pool):
        k = int(u not in sides[0])
        opened[k] += 1
        for v, st in real(u, rules, pool):
            if size(v) <= limit:
                sides[k].setdefault(v, sides[k][u] + 1)
            yield v, st

    sketch_search.steps = steps
    try:
        proof, made = round1.attempt(problem, setting, budget)
    finally:
        sketch_search.steps = real
    return proof, made, sides, opened


def nearest(sides):
    forms = []
    for side in sides:
        best = {}
        for v, d in side.items():
            key = tuple(sorted(Counter(summands(v)).items(), key=repr))
            if key not in best or (size(v), d) < best[key][0]:
                best[key] = ((size(v), d), v)
        forms.append(list(best.items()))
    index, rows = {}, []
    for f in forms:
        rows.append([[(index.setdefault(x, len(index)), n) for x, n in k] for k, _ in f])
    left, right = (np.zeros((len(r), len(index)), np.float32) for r in rows)
    for m, r in ((left, rows[0]), (right, rows[1])):
        for i, cells in enumerate(r):
            for j, n in cells:
                m[i, j] = n
    cost = np.array([c[1][0][0] for c in forms[1]]) * 1e-4      # ties: shorter pair
    best = (1e9, None)
    for i, x in enumerate(left):
        d = np.abs(right - x).sum(1) + cost + forms[0][i][1][0][0] * 1e-4
        j = int(d.argmin())
        if d[j] < best[0]:
            best = (float(d[j]), (i, j))
    i, j = best[1]
    a, b = forms[0][i][1][1], forms[1][j][1][1]
    return {"different_summands": int(np.abs(right[j] - left[i]).sum()),
            "from_left": show(a), "steps_from_left": sides[0][a],
            "from_right": show(b), "steps_from_right": sides[1][b]}


def job(args):
    problem, row = args
    left, out = TOTAL, []
    for i, setting in enumerate(ATTEMPTS):
        budget = left if i == len(ATTEMPTS) - 1 else min(setting["budget"], left)
        proof, made, sides, opened = watched(problem, setting, budget)
        assert (setting["method"], made) == tuple(row["terms_made"][i])
        assert proof is None or made > budget
        left -= made
        out.append({"method": setting["method"], "made": made, "opened": opened,
                    "deepest": [max(d.values()) for d in sides], **nearest(sides)})
    return {"id": row["id"], "kind": row["kind"], "attempts": out}


if __name__ == "__main__":
    rows = json.loads((HERE / "results.json").read_text(encoding="utf-8"))["results"]
    with Pool(4) as pool:
        res = pool.map(job, [(p, r) for p, r in zip(load(CASES), rows) if not r["solved"]], 1)
    (HERE / "stuck.json").write_text(json.dumps(res, ensure_ascii=False, indent=1) + "\n",
                                     encoding="utf-8")
    for r in res:
        for a in r["attempts"]:
            print(r["id"], r["kind"], a["method"], "differ:", a["different_summands"],
                  "opened", a["opened"], "deepest", a["deepest"])
            print("   L", a["steps_from_left"], a["from_left"])
            print("   R", a["steps_from_right"], a["from_right"])
