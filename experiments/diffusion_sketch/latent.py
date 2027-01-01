"""Terms as points in a small latent space (the "compressed picture").

Stable Diffusion does not denoise pixels; it denoises a compressed code.
Here the "pixels" are the shape vector of experiment 4b ((path, symbol)
coordinates) plus counts of parent-child symbol pairs, and the
compression is PCA fitted on training proofs only.
"""
import numpy as np

from problems import is_var, positions

DIM = 64


def counts(t):
    out = {}
    for path, u in positions(t):
        sym = u if is_var(u) else u[0]
        out[("at", path, sym)] = 1
        if not is_var(u):
            for i, c in enumerate(u[1:]):
                key = ("pair", sym, i if sym == "dot" else 0, c if is_var(c) else c[0])
                out[key] = out.get(key, 0) + 1
    return out


class Latent:
    def __init__(self, index, mean, basis, scale):
        self.index, self.mean, self.basis, self.scale = index, mean, basis, scale
        self.offset = mean @ basis

    @classmethod
    def fit(cls, terms):
        rows = [counts(t) for t in terms]
        index = {}
        for r in rows:
            for k in r:
                index.setdefault(k, len(index))
        X = np.zeros((len(rows), len(index)), np.float32)
        for i, r in enumerate(rows):
            for k, v in r.items():
                X[i, index[k]] = v
        mean = X.mean(0)
        cov = (X - mean).T @ (X - mean) / len(X)
        w, V = np.linalg.eigh(cov)
        basis = V[:, ::-1][:, :DIM].astype(np.float32)
        kept = w[::-1][:DIM].sum() / w.sum()
        scale = float(np.sqrt(w[::-1][:DIM].sum() / DIM))
        lat = cls(index, mean, basis, scale)
        lat.kept = float(kept)
        return lat

    def __call__(self, t):
        z = -self.offset
        for k, v in counts(t).items():
            i = self.index.get(k)
            if i is not None:
                z = z + v * self.basis[i]
        return z / self.scale
