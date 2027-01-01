"""Fit the latent space, then train the diffusion model and the control.

python3 train.py diffusion | python3 train.py regression   (CPU, minutes)
"""
import itertools
import pickle
import random
import sys
import time

import numpy as np
import torch

from latent import DIM, Latent
from model import K, T, Net, alpha_bar, hyp_code, sample
from problems import HERE, rename

DATA = HERE / "data"


def line(s, t):
    f = (np.arange(1, K + 1) / (K + 1))[:, None]
    return s[None] * (1 - f) + t[None] * f


def prepare():
    if (DATA / "train.npz").exists():
        return
    train = pickle.load(open(DATA / "train.pkl", "rb"))
    rng = random.Random(0)
    perms = [dict(zip("abp", q)) for q in itertools.permutations("abp")]
    # Random renamings of a, b, p: the theory does not care about names.
    items = [(h, p, m) for h, p in train for m in rng.sample(perms, 2)]
    paths = [[rename(x, m) for x in p] for _, p, m in items]
    pool = [x for p in paths for x in p]
    lat = Latent.fit(rng.sample(pool, min(20000, len(pool))))
    print("latent keeps", round(lat.kept, 3), "of the variance from", len(lat.index), "coordinates")
    conds, ways, hops = [], [], []
    for (h, _, m), p in zip(items, paths):
        z = np.stack([lat(x) for x in p])
        hops += list(np.linalg.norm(np.diff(z, axis=0), axis=1))
        idx = np.rint(np.arange(1, K + 1) / (K + 1) * (len(p) - 1)).astype(int)
        hy = [(n, rename(l, m), rename(r, m)) for n, l, r in h]
        conds.append(np.concatenate([z[0], z[-1], hyp_code(hy)]))
        ways.append(z[idx] - line(z[0], z[-1]))
    ways = np.stack(ways).astype(np.float32)
    lat.hop = float(np.median(hops))
    lat.res = float(ways.std())
    pickle.dump(lat, open(DATA / "latent.pkl", "wb"))
    np.savez(DATA / "train.npz", cond=np.stack(conds).astype(np.float32), ways=ways / lat.res)
    print("examples", len(ways), "median hop", round(lat.hop, 3))


def main(kind, steps=6000, batch=256):
    d = np.load(DATA / "train.npz")
    cond, ways = torch.tensor(d["cond"]), torch.tensor(d["ways"]).flatten(1)
    torch.manual_seed(0)
    # The last 5% (sorted data, so whole theorems) watch for overfitting.
    n = int(len(cond) * 0.95)
    net = Net()
    ema = Net()
    ema.load_state_dict(net.state_dict())
    opt = torch.optim.AdamW(net.parameters(), 4e-4, weight_decay=0.02)
    sched = torch.optim.lr_scheduler.OneCycleLR(opt, 4e-4, steps, pct_start=0.1)
    ab, t0 = alpha_bar(), time.time()

    def loss_of(f, i):
        x0, c = ways[i], cond[i]
        if kind == "regression":
            z = torch.zeros(len(i))
            return ((f(torch.zeros_like(x0), z, c, z) - x0) ** 2).mean()
        t = torch.randint(1, T + 1, (len(i),))
        a = ab[t][:, None]
        x = a.sqrt() * x0 + (1 - a).sqrt() * torch.randn_like(x0)
        drop = (torch.rand(len(i)) < 0.1).float() if f.training else torch.zeros(len(i))
        return ((f(x, t.float(), c, drop) - x0) ** 2).mean()

    for step in range(1, steps + 1):
        loss = loss_of(net, torch.randint(0, n, (batch,)))
        opt.zero_grad()
        loss.backward()
        torch.nn.utils.clip_grad_norm_(net.parameters(), 1.0)
        opt.step()
        sched.step()
        with torch.no_grad():
            for a, b in zip(ema.parameters(), net.parameters()):
                a.lerp_(b, 0.005 if step > 500 else 0.1)
        if step % 1000 == 0:
            ema.eval()
            with torch.no_grad():
                held = loss_of(ema, torch.arange(n, len(cond))[:4000]).item()
            print(kind, step, f"train {loss.item():.3f} held-out {held:.3f} {time.time() - t0:.0f}s", flush=True)
    torch.save(ema.state_dict(), DATA / f"{kind}.pt")


if __name__ == "__main__":
    prepare()
    torch.set_num_threads(2)
    if len(sys.argv) > 1:
        main(sys.argv[1])
