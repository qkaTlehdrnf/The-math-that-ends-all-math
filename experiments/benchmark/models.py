"""Small finite examples, used only to throw away false candidates."""
import random
from itertools import product

import numpy as np

from terms import is_var, variables


def group_tables():
    for n in (2, 3, 4, 5):
        r = np.arange(n)
        yield (r[:, None] + r) % n, (-r) % n, 0
    perms = list(__import__("itertools").permutations(range(3)))
    ix = {p: i for i, p in enumerate(perms)}
    mul = np.array([[ix[tuple(a[b[k]] for k in range(3))] for b in perms] for a in perms])
    yield mul, np.array([int(np.where(row == 0)[0][0]) for row in mul]), 0


def library(rng):
    for mul, inv, one in group_tables():
        yield mul, inv, one
        n = len(mul)
        z = np.full((n + 1, n + 1), n)                  # the same with a zero added
        z[:n, :n] = mul
        yield z, np.append(inv, n), one
        f = np.array([rng.randrange(n + 1) for _ in range(n + 1)])
        yield z, f, one
        g = f.copy()
        g[one] = one
        yield z, g, one
    for n in (2, 3):
        r = np.arange(n)
        yield np.repeat(r[:, None], n, 1), r, 0         # x * y = x
        yield np.repeat(r[None], n, 0), r, 0            # x * y = y
    for bits in product((0, 1), repeat=4):
        yield np.array(bits).reshape(2, 2), np.arange(2), 0
    for n in (3, 4, 5, 7):
        r = np.arange(n)
        for a, b, c in product(range(n), range(n), (0, 1)):
            yield (a * r[:, None] + b * r + c) % n, r, 0
    for _ in range(4000):
        yield np.array([rng.randrange(3) for _ in range(9)]).reshape(3, 3), np.arange(3), 0


def value(t, model, env):
    mul, inv, one = model
    if is_var(t):
        return env[t]
    if len(t) == 1:
        return env[t[0]] if t[0] != "1" else one
    if t[0] == "i":
        return inv[value(t[1], model, env)]
    a, b = value(t[1], model, env), value(t[2], model, env)
    return mul[a, inv[b]] if t[0] == "/" else mul[a, b]


def grid(names, n, cap, rng):
    if n ** len(names) <= cap:
        cols = np.array(list(product(range(n), repeat=len(names)))).reshape(-1, len(names))
    else:
        cols = np.array([[rng.randrange(n) for _ in names] for _ in range(cap)])
    return {v: cols[:, i] for i, v in enumerate(names)}


FOUND = {}


class Examples:
    def __init__(self, p, keep=14):
        rng = random.Random(0)
        general = [r for r in p["rules"] if not r[0].startswith("h")]
        hyps = [r for r in p["rules"] if r[0].startswith("h")]
        consts = sorted({c for e in [p["s"], p["t"], *(x for h in hyps for x in h[1:])] for c in _consts(e)})
        self.free, self.given, self.cache = [], [], {}
        found, seen = FOUND.get(tuple(general), []), set()
        for m in [] if found else library(rng):
            key = (m[0].tobytes(), m[1].tobytes())
            if key in seen or len(found) >= 60:
                continue
            seen.add(key)
            if all(self._holds(l, r, m, rng) for _, l, r in general):
                found.append(m)
        FOUND[tuple(general)] = found
        found.sort(key=lambda m: -len({tuple(x) for x in m[0]}))
        for m in found[:keep]:
            env = grid(consts, len(m[0]), 1300, rng)
            ok = np.ones(len(next(iter(env.values()))), bool)
            for _, l, r in hyps:
                ok &= np.broadcast_to(value(l, m, env) == value(r, m, env), ok.shape)
            self.given.append((m, {k: v[ok][:200] for k, v in env.items()}))
            pick = np.array(rng.sample(range(len(ok)), min(200, len(ok))))
            self.free.append((m, {k: v[pick] for k, v in env.items()}))
        self.count = len(found)

    @staticmethod
    def _holds(l, r, m, rng):
        vs = sorted(variables(l) | variables(r))
        env = grid(vs, len(m[0]), 8000, rng)
        return bool(np.all(value(l, m, env) == value(r, m, env)))

    def values(self, t, space):
        out = []
        for m, env in getattr(self, space):
            n = len(next(iter(env.values())))
            out.append(np.broadcast_to(value(t, m, env), (n,)).astype(np.int8).tobytes())
        return b"|".join(out)


def _consts(t):
    if len(t) == 1:
        return {t[0]} - {"1"}
    return set().union(*map(_consts, t[1:]))
