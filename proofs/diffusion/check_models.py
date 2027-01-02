"""Do the retrained models behave like the published ones of experiment 6?

Same problems, same budgets; compares with its tuning.txt and results.json.
It says nothing about which method is better on new theorems.
"""
import json
import pickle
from multiprocessing import Pool

import numpy as np

from sketch import EXP, KINDS, search_with, tuned
from problems import PROBLEMS


def one(job):
    import torch
    torch.set_num_threads(1)
    p, kind, budget = job
    proof, made = search_with(p, kind, budget)
    return proof is not None, made


def main():
    data = {f: pickle.load(open(EXP / "data" / f"{f}.pkl", "rb")) for f in ("val", "test")}
    old = json.load(open(EXP / "results.json"))
    lines = [x.rsplit(None, 1) for x in open(EXP / "tuning.txt").read().splitlines()]
    val_old = {k: v for k, v in lines}
    famous = [(n.split(":")[0], h, s, t) for n, h, s, t in PROBLEMS]
    with Pool(4) as pool:
        for kind in KINDS:
            r = pool.map(one, [(p, kind, 3000) for p in data["val"]])
            score = np.exp(np.mean([np.log(c + 1) + (not ok) for ok, c in r]))
            print(f"val  {kind:10} solved {sum(ok for ok, _ in r)}/80  score {score:.0f}"
                  f"  published {val_old[f'{kind} {tuple(tuned()[kind])}']}")
        for kind in KINDS:
            r = pool.map(one, [(p, kind, 20000) for p in data["test"] + famous])
            new, was = [c for _, c in r], [old[kind][p[0]][1] for p in data["test"] + famous]
            g = [np.exp(np.mean(np.log(np.array(x[:150]) + 1))) for x in (new, was)]
            print(f"test {kind:10} solved {sum(ok for ok, _ in r[:150])}/150  terms {g[0]:.0f}"
                  f"  published {g[1]:.0f}  identical {sum(a == b for a, b in zip(new, was))}/153"
                  f"  famous {new[150:]} published {was[150:]}")


if __name__ == "__main__":
    main()
