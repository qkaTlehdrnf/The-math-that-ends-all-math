"""Loading problems, and the searches of experiments 2, 3 and 6 for any
set of equations (one sort)."""
import heapq
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
for d in ("equational", "docking", "famous_theorems", "diffusion_sketch"):
    sys.path.insert(0, str(HERE.parent / d))
from terms import is_var, positions, size, steps, variables  # noqa: E402
from guided import _join, price_table  # noqa: E402

PRICES, SLACK = {0: 3, 1: 2, "default": 1}, 10
I = ("1",)
WEIGHT = 5.0              # chosen by tune.py on random theorems


def m(a, b): return ("*", a, b)
def inv(a): return ("i", a)


AXIOMS = {
    "assoc": (m(m("x", "y"), "z"), m("x", m("y", "z"))),
    "comm": (m("x", "y"), m("y", "x")),
    "one_mul": (m(I, "x"), "x"),
    "mul_one": (m("x", I), "x"),
    "inv_mul": (m(inv("x"), "x"), I),
    "div": (("/", "x", "y"), m("x", inv("y"))),
    "inv_inv": (inv(inv("x")), "x"),
    "inv_mul_rev": (inv(m("x", "y")), m(inv("y"), inv("x"))),
    "inv_one": (inv(I), I),
}


def constant(t):
    """Theorem variables become fixed unknowns c_a, c_b, ..."""
    if len(t) == 1:
        return I if t[0] == "1" else ("c_" + t[0],)
    return (t[0],) + tuple(constant(x) for x in t[1:])


def schematic(t):
    if len(t) == 1:
        return I if t[0] == "1" else "v_" + t[0]
    return (t[0],) + tuple(schematic(x) for x in t[1:])


def load(name):
    from mathlib_extract import CLASSES
    out = []
    for i, p in enumerate(json.load(open(HERE / f"{name}.json"))):
        if "law" in p:
            rules = [("law", *map(schematic, p["law"]))]
        else:
            rules = [(a, *AXIOMS[a]) for a in CLASSES[p["cls"]]]
        rules += [(f"h{k}", constant(l), constant(r)) for k, (l, r) in enumerate(p["hyps"])]
        s, t = map(constant, p["goal"])
        out.append(dict(p, id=f"{name}{i}", rules=rules, s=s, t=t))
    return out


def leaves(*terms):
    out = []
    for t in terms:
        for _, u in positions(t):
            if not is_var(u) and len(u) == 1 and u not in out:
                out.append(u)
    return out


def shape(t):
    """Shape vector of experiment 4b plus parent-child counts, unprojected."""
    from latent import counts
    return counts(t)


class NearGoal:
    """Distance to the other end in raw shape space; nothing is trained."""
    def __init__(self, s, t, rules, pool):
        self.ends = [(shape(t), 0), (shape(s), 0)]
        self.ends = [(v, sum(x * x for x in v.values())) for v, _ in self.ends]
        ds = []
        for u in (s, t):
            a = shape(u)
            for v, _ in list(steps(u, rules, pool))[:200]:
                b = shape(v)
                ds.append(sum((a.get(k, 0) - b.get(k, 0)) ** 2 for k in a.keys() | b.keys()) ** .5)
        self.hop = sorted(ds)[len(ds) // 2] if ds else 1.0

    def __call__(self, v, side):
        goal, norm = self.ends[side]
        d = norm
        for k, x in shape(v).items():
            d += x * x - 2 * x * goal.get(k, 0)
        return max(d, 0) ** .5 / self.hop


def search(s, t, rules, budget, guide=None, weight=0.0, docking=True, seconds=10.0, seen=None):
    """Two-way search growing the end with fewer waiting terms.
    Rules named L... are derived theorems l = r with r simpler; they are
    only used from l to r. `seen` collects the expanded terms.
    Returns (proof or None, terms made, seconds)."""
    t0 = time.time()
    if s == t:
        return [], 0, 0.0
    price = price_table(rules, PRICES if docking else {"default": 1})
    limit = max(size(s), size(t)) + SLACK
    pool = leaves(s, t, *(x for r in rules for x in r[1:]))
    if guide == "goal":
        guide = NearGoal(s, t, rules, pool)
    tab, dist = ({s: None}, {t: None}), ({s: 0.0}, {t: 0.0})
    heap, done, h = ([(0.0, 0, s)], [(0.0, 0, t)]), (set(), set()), ({}, {})
    made = tick = 0
    while (heap[0] or heap[1]) and made < budget and time.time() - t0 < seconds:
        k = 1 if not heap[0] else 0 if not heap[1] else int(len(heap[1]) < len(heap[0]))
        u = heapq.heappop(heap[k])[2]
        if u in done[k]:
            continue
        done[k].add(u)
        if seen is not None:
            seen.append(u)
        g = dist[k][u]
        for v, st in steps(u, rules, pool):
            if size(v) > limit or (st[0][0] == "L" and st[1] == "<-"):
                continue
            nd = g + price[(st[0], st[1])]
            if v not in tab[k]:
                made += 1
                h[k][v] = weight * guide(v, k) if guide else 0.0
            if nd < dist[k].get(v, 1e9) and v not in done[k]:
                dist[k][v], tab[k][v], tick = nd, (u, st), tick + 1
                heapq.heappush(heap[k], (nd + h[k].get(v, 0.0), tick, v))
            if v in tab[1 - k]:
                return _join(tab, v, k), made, time.time() - t0
    return None, made, time.time() - t0
