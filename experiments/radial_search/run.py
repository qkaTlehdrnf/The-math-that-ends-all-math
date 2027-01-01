"""Compare the three searchers on random theories.

python3 run.py            # default grid, prints a Markdown table
"""
import random
import statistics as st
import sys

from theory import random_theory, closure
from functools import partial
from search import forward, backward, bidirect, hybrid, shape, check

SEARCHERS = {"forward": forward, "backward": backward, "bidirect": bidirect,
             "hybrid1": partial(hybrid, rounds=1), "hybrid2": partial(hybrid, rounds=2),
             "hybrid3": partial(hybrid, rounds=3)}


def run(n_theories=20, goals_per=15, min_depth=6, **kw):
    costs = {k: [] for k in SEARCHERS}
    lengths = {k: [] for k in SEARCHERS}
    depths = {k: [] for k in SEARCHERS}
    wins = {k: 0 for k in SEARCHERS}
    n = 0
    for t in range(n_theories):
        th = random_theory(seed=t, **kw)
        depth = closure(th)
        cands = [f for f, d in depth.items() if d >= min_depth]
        rng = random.Random(1000 + t)
        for g in rng.sample(cands, min(goals_per, len(cands))):
            row = {}
            for name, fn in SEARCHERS.items():
                proof, cost = fn(th, g)
                assert proof is not None and check(th, proof, g), (name, t, g)
                row[name] = cost
                costs[name].append(cost)
                L, D = shape(th, proof, g)
                lengths[name].append(L)
                depths[name].append(D)
            wins[min(row, key=row.get)] += 1
            n += 1
    return n, costs, wins, lengths, depths


def main():
    settings = [
        ("sparse, rules = 1.5 x facts", dict(n_rules=900)),
        ("medium, rules = 2.5 x facts", dict(n_rules=1500)),
        ("dense, rules = 5 x facts", dict(n_rules=3000)),
    ]
    for label, kw in settings:
        n, c, w, L, D = run(**kw)
        print(f"\n### {label} ({n} goals)\n")
        print("| searcher | median cost | mean cost | fastest on | median proof length | median proof depth |")
        print("| --- | --- | --- | --- | --- | --- |")
        for k in SEARCHERS:
            print(f"| {k} | {int(st.median(c[k]))} | {int(st.mean(c[k]))} | {w[k]} | {st.median(L[k]):.0f} | {st.median(D[k]):.0f} |")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
