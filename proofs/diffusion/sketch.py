"""Sketches of a proof and the exact search that follows them.

    from sketch import search_with, sketches
    proof, made = search_with(problem, "diffusion", 20000)

problem is (name, hyps, lhs, rhs) as in experiments/famous_theorems/inner.py.
A sketch is only a guide for the order of the search. Everything returned
as a proof has been replayed by check_proof with the axioms, the hypotheses
and the extra rules given. check_proof does not check the extra rules
themselves: whoever passes them must have proved them.

Needs the trained files in experiments/diffusion_sketch/data/ (README.md).
"""
import json
import pickle
import sys
from functools import lru_cache
from pathlib import Path

import numpy as np

EXP = Path(__file__).resolve().parents[2] / "experiments" / "diffusion_sketch"
sys.path.insert(0, str(EXP))
from problems import AXIOMS, Z  # noqa: E402  (also puts experiments 2, 3, 5 on the path)
from sketch_search import search  # noqa: E402
from terms import check_proof  # noqa: E402

KINDS = ("diffusion", "regression", "line", "goal")
N_SKETCH = 8  # diffusion draws this many, as published
ATOMS = {("a",), ("b",), ("p",)}


@lru_cache(None)
def latent():
    return pickle.load(open(EXP / "data" / "latent.pkl", "rb"))


@lru_cache(None)
def tuned():
    return json.load(open(EXP / "tuned.json"))


@lru_cache(None)
def net(kind):
    import torch
    from model import Net
    n = Net()
    n.load_state_dict(torch.load(EXP / "data" / f"{kind}.pt"))
    return n.eval()


def model_hyp(hyps):
    """The hypotheses the models can read: the first one of a kind they were
    trained on, x.y = 0 or x.x = y.y for two different letters. The search
    still uses every hypothesis; only the sketch is drawn without the rest."""
    def pair(t):
        return t[1:] if t[0] == "dot" and set(t[1:]) <= ATOMS else None
    for n, l, r in hyps:
        for x, y in ((l, r), (r, l)):
            p, q = pair(x), pair(y)
            if p and p[0] != p[1] and y == Z:
                return [(n, x, y)]
            if p and q and p[0] == p[1] and q[0] == q[1] and p != q:
                return [(n, x, y)]
    return []


def fully_read(problem):
    """False when the models do not see some hypothesis of the problem."""
    return len(problem[1]) == len(model_hyp(problem[1]))


def sketches(problems, kind, seed=0):
    """One array (sketches, waypoints, 64) per problem; no waypoints for "goal".
    Each problem is drawn on its own, so the result does not depend on which
    other problems are in the list."""
    if kind not in KINDS:
        raise ValueError(f"kind must be one of {KINDS}")
    import torch
    from model import K, hyp_code, sample
    from train import line
    lat, out = latent(), []
    for _, hyps, s, t in problems:
        zs, zt = lat(s), lat(t)
        base = line(zs, zt)[None]
        if kind == "goal":
            base = base[:, :0]
        elif kind != "line":
            cond = np.concatenate([zs, zt, hyp_code(model_hyp(hyps))])
            cond = torch.tensor(cond, dtype=torch.float32)[None]
            if kind == "diffusion":
                dev = sample(net(kind), cond, N_SKETCH, seed=seed)[0]
            else:
                z = torch.zeros(1)
                with torch.no_grad():
                    dev = net(kind)(torch.zeros(1, K * len(zs)), z, cond, z).view(1, K, -1)
            base = base + lat.res * dev.numpy()
        out.append(base)
    return out


def search_with(problem, kind, budget, extra_rules=(), seed=0):
    """(proof or None, terms made). extra_rules: (name, lhs, rhs), with
    vector variables called u, v, w and number variables called x, y, z."""
    _, hyps, s, t = problem
    given = list(hyps) + list(extra_rules)
    names = [n for n, _, _ in AXIOMS + given]
    if len(set(names)) < len(names):
        raise ValueError("two rules share a name")
    sk = sketches([problem], kind, seed)[0]
    if s == t:
        return [], 0
    proof, made = search(s, t, given, budget, latent(), sk, *tuned()[kind])
    if proof is not None and not check_proof(s, t, proof, AXIOMS + given):
        raise AssertionError(f"check_proof rejected the result for {problem[0]}")
    return proof, made
