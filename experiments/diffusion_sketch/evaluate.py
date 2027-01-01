"""Compare searchers on theorems whose (start, hypothesis) was never trained on.

python3 evaluate.py val     # tune weight and nearness of every variant
python3 evaluate.py test    # held-out walks + Pythagoras, cosine, Thales
"""
import json
import pickle
import sys
import time
from multiprocessing import Pool

import numpy as np

from problems import AXIOMS, CONSTS, HERE, PROBLEMS, SLACK, size

DATA = HERE / "data"
GRID = [(w, n) for w in (3.0, 10.0, 30.0) for n in (0.5, 1.5, 4.0)]
VARIANTS = ("goal", "line", "regression", "diffusion")
N_SKETCH = 8
LAT = None


def make_sketches(problems, lat):
    import torch
    from model import K, Net, hyp_code, sample
    from train import line
    ends = [(lat(s), lat(t)) for _, _, s, t in problems]
    cond = torch.tensor(np.stack([np.concatenate([a, b, hyp_code(h)])
                                  for (a, b), (_, h, _, _) in zip(ends, problems)]), dtype=torch.float32)
    base = np.stack([line(a, b) for a, b in ends])[:, None]
    nets = {}
    for kind in ("regression", "diffusion"):
        nets[kind] = Net()
        nets[kind].load_state_dict(torch.load(DATA / f"{kind}.pt"))
        nets[kind].eval()
    z = torch.zeros(len(cond))
    with torch.no_grad():
        reg = nets["regression"](torch.zeros(len(cond), K * base.shape[-1]), z, cond, z)
    dif = sample(nets["diffusion"], cond, N_SKETCH).numpy()
    return {"goal": base[:, :, :0], "line": base,
            "regression": base + lat.res * reg.numpy().reshape(len(cond), 1, K, -1),
            "diffusion": base + lat.res * dif}


def init():
    global LAT
    LAT = pickle.load(open(DATA / "latent.pkl", "rb"))


def work(job):
    from search import two_way
    from sketch_search import search
    from terms import check_proof
    from inner import use_types
    key, (_, hyps, s, t), budget, sk, w, n = job
    t0 = time.time()
    if key[1] == "plain two-way":
        use_types()
        p, c = two_way(s, t, AXIOMS + hyps, CONSTS, max(size(s), size(t)) + SLACK, budget)
    else:
        p, c = search(s, t, hyps, budget, LAT, sk, w, n)
    if p is not None:
        assert check_proof(s, t, p, AXIOMS + hyps)
    return key, None if p is None else len(p), c, time.time() - t0


def run(jobs):
    with Pool(4, init) as pool:
        return pool.map(work, jobs, chunksize=1)


def main(split):
    lat = pickle.load(open(DATA / "latent.pkl", "rb"))
    problems = pickle.load(open(DATA / f"{split}.pkl", "rb"))
    if split == "test":
        problems = problems + [(n.split(":")[0], h, s, t) for n, h, s, t in PROBLEMS]
    sk = make_sketches(problems, lat)
    jobs = []
    if split == "val":
        for i, p in enumerate(problems):
            jobs.append(((i, "docking", 0), p, 3000, None, 0, 0))
            jobs += [((i, v, g), p, 3000, sk[v][i], *GRID[g]) for v in VARIANTS for g in range(len(GRID))]
        res, score = run(jobs), {}
        for (_, v, g), ln, c, _ in res:
            score.setdefault((v, g), []).append(np.log(c + 1) + (ln is None))
        best = {}
        for (v, g), x in sorted(score.items()):
            print(v, GRID[g] if v != "docking" else "", f"{np.exp(np.mean(x)):.0f}")
            if v != "docking" and (v not in best or np.mean(x) < best[v][0]):
                best[v] = (float(np.mean(x)), GRID[g])
        json.dump({v: b[1] for v, b in best.items()}, open(HERE / "tuned.json", "w"))
        return
    tuned = json.load(open(HERE / "tuned.json"))
    for i, p in enumerate(problems):
        jobs += [((i, v), p, 20000, None, 0, 0) for v in ("plain two-way", "docking")]
        jobs += [((i, v), p, 20000, sk[v][i], *tuned[v]) for v in VARIANTS]
    res = run(jobs)
    out = {}
    for (i, v), ln, c, sec in res:
        out.setdefault(v, {})[problems[i][0]] = (ln, c, round(sec, 2))
    json.dump(out, open(HERE / "results.json", "w"), indent=0)
    names = [p[0] for p in problems]
    walks, famous = names[:-3], names[-3:]
    print("| search | solved (of %d) | geometric mean of terms made | median | mean seconds | " % len(walks) + " | ".join(famous) + " |")
    print("| --- " * 8 + "|")
    for v, r in out.items():
        c = np.array([r[n][1] for n in walks])
        fam = " | ".join(str(r[n][1]) + ("" if r[n][0] else "+") for n in famous)
        print(f"| {v} | {sum(r[n][0] is not None for n in walks)} | {np.exp(np.log(c + 1).mean()):.0f} | {np.median(c):.0f} | {np.mean([r[n][2] for n in walks]):.2f} | {fam} |")
    base = np.log(np.array([out['docking'][n][1] for n in walks]) + 1)
    rng = np.random.default_rng(0)
    print("\nRatio of terms made to another search (geometric mean, 95% bootstrap interval; below 1 is better)\n")
    for a, b in [(v, "docking") for v in VARIANTS] + [("diffusion", v) for v in VARIANTS[:-1]]:
        d = np.log([out[a][n][1] + 1 for n in walks]) - np.log([out[b][n][1] + 1 for n in walks])
        bs = np.exp(rng.choice(d, (4000, len(d))).mean(1))
        print(f"- {a} / {b}: {np.exp(d.mean()):.2f} ({np.quantile(bs, .025):.2f} to {np.quantile(bs, .975):.2f})")


if __name__ == "__main__":
    main(sys.argv[1])
