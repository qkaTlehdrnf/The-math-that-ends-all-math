"""A small latent diffusion model that sketches a whole proof at once.

Input  : start, goal and hypothesis (the "prompt").
Output : K waypoints in latent space, all denoised together, so no
         waypoint is written before another.
What is denoised is the deviation from the straight line start -> goal.
`Net` is also used for a control that predicts the waypoints in one shot
with the same inputs and size but no noise (plain regression).
"""
import numpy as np
import torch
from torch import nn

from latent import DIM

K, T = 8, 200
HYP = 6


def hyp_code(hyps):
    """[none, perpendicular, equal length] + which of a, b, p is involved...
    each pair of letters is identified by the letter left out."""
    v = np.zeros(HYP, np.float32)
    if not hyps:
        v[0] = 1
        return v
    _, l, r = hyps[0]
    used = {l[1][0], l[2][0]} | ({r[1][0]} if r != ("0",) else set())
    v[1 if r == ("0",) else 2] = 1
    v[3 + "abp".index((set("abp") - used).pop())] = 1
    return v


class Net(nn.Module):
    def __init__(self, width=768, blocks=4):
        super().__init__()
        self.inp = nn.Linear(K * DIM + 2 * DIM + HYP + 1 + 32, width)
        self.blocks = nn.ModuleList(
            nn.Sequential(nn.LayerNorm(width), nn.Linear(width, width), nn.SiLU(),
                          nn.Dropout(0.1), nn.Linear(width, width)) for _ in range(blocks))
        self.out = nn.Sequential(nn.LayerNorm(width), nn.Linear(width, K * DIM))

    def forward(self, x, t, cond, drop):
        f = 2.0 ** torch.arange(16) * 0.1
        a = (t / T)[:, None] * f
        keep = (1 - drop)[:, None]
        h = self.inp(torch.cat([x, cond * keep, keep, a.sin(), a.cos()], 1))
        for b in self.blocks:
            h = h + b(h)
        return self.out(h)


def alpha_bar():
    s = torch.arange(T + 1) / T
    f = torch.cos((s + 0.008) / 1.008 * torch.pi / 2) ** 2
    return (f / f[0]).clamp(1e-4, 1)


@torch.no_grad()
def sample(net, cond, n, guidance=1.5, steps=20, seed=0, trace=None):
    """DDIM sampling with classifier-free guidance; n sketches per prompt."""
    g = torch.Generator().manual_seed(seed)
    ab = alpha_bar()
    cond = cond.repeat_interleave(n, 0)
    x = torch.randn(len(cond), K * DIM, generator=g)
    ts = torch.linspace(T, 0, steps + 1).round().long()
    zero, one = torch.zeros(len(cond)), torch.ones(len(cond))
    for a, b in zip(ts[:-1], ts[1:]):
        tt = torch.full((len(cond),), float(a))
        with_c, without = net(x, tt, cond, zero), net(x, tt, cond, one)
        x0 = without + guidance * (with_c - without)
        eps = (x - ab[a].sqrt() * x0) / (1 - ab[a]).sqrt().clamp(min=1e-3)
        x = ab[b].sqrt() * x0 + (1 - ab[b]).sqrt() * eps
        if trace is not None:
            trace.append(x.view(-1, n, K, DIM).clone())
    return x0.view(-1, n, K, DIM)
