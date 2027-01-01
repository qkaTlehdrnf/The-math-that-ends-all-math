"""Look at one sketch, and have Lean check the proofs found with sketches.

python3 show_sketch.py            # the Pythagoras sketch, noise to finish
python3 show_sketch.py lean       # writes SketchProofs.lean (153 theorems)
"""
import json
import pickle
import sys

import numpy as np
import torch

from evaluate import DATA, make_sketches
from latent import DIM
from model import K, Net, hyp_code, sample
from problems import AXIOMS, HERE, POOL, PROBLEMS, size, steps
from sketch_search import search
from terms import check_proof, show
from train import line


def sketch():
    lat = pickle.load(open(DATA / "latent.pkl", "rb"))
    _, hyps, s, t = PROBLEMS[0]
    zs, zt = lat(s), lat(t)
    net = Net()
    net.load_state_dict(torch.load(DATA / "diffusion.pt"))
    net.eval()
    cond = torch.tensor(np.concatenate([zs, zt, hyp_code(hyps)]), dtype=torch.float32)[None]
    trace = []
    sample(net, cond, 1, trace=trace)
    # A waypoint is a point, not a term, so show the nearest term among
    # those reachable in a few steps from the start or the goal.
    near, layer = {s, t}, [s, t]
    while len(near) < 6000:
        layer = [v for u in layer for v, _ in steps(u, AXIOMS + hyps, POOL) if size(v) <= 15]
        layer = list(dict.fromkeys(v for v in layer if v not in near))
        near |= set(layer)
    near = sorted(near, key=repr)
    Z = np.stack([lat(v) for v in near])
    for stage in (0, 9, 19):
        w = line(zs, zt) + lat.res * trace[stage][0, 0].numpy()
        print(f"\nafter {stage + 1} of 20 denoising steps")
        for k in range(K):
            d = np.linalg.norm(Z - w[k], axis=1) / lat.hop
            print(f"  {k + 1}  {show(near[d.argmin()])}   (distance {d.min():.2f} hops)")


def lean():
    from lean_export import write
    lat = pickle.load(open(DATA / "latent.pkl", "rb"))
    problems = pickle.load(open(DATA / "test.pkl", "rb")) + list(PROBLEMS)
    sk, (w, n) = make_sketches(problems, lat)["diffusion"], json.load(open(HERE / "tuned.json"))["diffusion"]
    found = []
    for (name, hyps, s, t), x in zip(problems, sk):
        proof, _ = search(s, t, hyps, 20000, lat, x, w, n)
        assert proof is not None and check_proof(s, t, proof, AXIOMS + hyps)
        found.append((name, hyps, s, t, proof))
    write(found, HERE / "SketchProofs.lean")
    print(len(found), "theorems written")


if __name__ == "__main__":
    lean() if sys.argv[1:] == ["lean"] else sketch()
