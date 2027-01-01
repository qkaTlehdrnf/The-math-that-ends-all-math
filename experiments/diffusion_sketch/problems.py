"""Random theorems in the inner-product axioms of experiment 5.

python3 problems.py            # writes data/train.pkl, data/val.pkl, data/test.pkl

Training pairs carry a proof: a cheapest-first tree grows from a random
start, and far, tidy terms in it become goals. Validation and test goals
come from random walks instead, kept only if plain two-way search makes
500 terms without solving them (the easy ones say nothing). The docking
and sketch searches play no part in that choice.
(start, hypothesis) pairs are split up to renaming a, b, p; the starts of
Pythagoras, the law of cosines and Thales never enter any split.
"""
import hashlib
import heapq
import itertools
import pickle
import random
import sys
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
for d in ("equational", "docking", "famous_theorems"):
    sys.path.insert(0, str(HERE.parent / d))
from terms import is_var, positions, size  # noqa: E402
from guided import price_table  # noqa: E402
from inner import (AXIOMS, PROBLEMS, Z, add, dot, vadd, vneg,  # noqa: E402
                   typed_steps as steps)

PRICES = {0: 3, 1: 2, "default": 1}
CONSTS = ["0", "a", "b", "p"]
POOL = [(c,) for c in CONSTS]
ATOMS = [(c,) for c in "abp"]
SLACK = 6


def rename(t, m):
    return t if is_var(t) else (m.get(t[0], t[0]),) + tuple(rename(x, m) for x in t[1:])


def canonical(s, hyps):
    eqs = [(l, r) for _, l, r in hyps]
    return min(repr((rename(s, m), [(rename(l, m), rename(r, m)) for l, r in eqs]))
               for m in (dict(zip("abp", q)) for q in itertools.permutations("abp")))


FAMOUS_STARTS = {canonical(s, []) for _, _, s, _ in PROBLEMS}


def random_start(rng):
    def vector():
        atoms = [rng.choice(ATOMS) for _ in range(rng.choice((1, 2, 2, 2)))]
        atoms = [vneg(x) if rng.random() < .25 else x for x in atoms]
        return atoms[0] if len(atoms) == 1 else vadd(*atoms)
    s = dot(vector(), vector())
    if rng.random() < .25:
        s = add(s, dot(rng.choice(ATOMS), rng.choice(ATOMS)))
    x, y = rng.sample(ATOMS, 2)
    hyps = rng.choice([[], [("H", dot(x, y), Z)], [("H", dot(x, x), dot(y, y))]])
    return s, hyps


def split_of(s, hyps):
    h = int(hashlib.sha256(canonical(s, hyps).encode()).hexdigest(), 16) % 10
    return "test" if h == 0 else "val" if h == 1 else "train"


def tidy(t):
    """No leftover x + 0 or x + (-x)."""
    for _, u in positions(t):
        if not is_var(u) and u[0] == "+":
            if Z in u[1:] or u[2] == ("neg", u[1]) or u[1] == ("neg", u[2]):
                return False
    return True


def tree_problems(seed, grow=2500, per_start=14):
    rng = random.Random(seed)
    while True:
        s, hyps = random_start(rng)
        if canonical(s, []) not in FAMOUS_STARTS and split_of(s, hyps) == "train":
            break
    rules, limit = AXIOMS + hyps, size(s) + SLACK
    price = price_table(rules, PRICES)
    dist, prev, depth, heap, tick, done = {s: 0}, {s: None}, {s: 0}, [(0, 0, s)], 0, set()
    while heap and len(dist) < grow:
        g, _, u = heapq.heappop(heap)
        if u in done:
            continue
        done.add(u)
        for v, st in steps(u, rules, POOL):
            nd = g + price[(st[0], st[1])]
            if size(v) <= limit and nd < dist.get(v, 1e9):
                dist[v], prev[v], tick = nd, u, tick + 1
                heapq.heappush(heap, (nd, tick, v))
    by_len = {}
    for t in done:
        if size(t) <= size(s) + 4 and tidy(t):
            path = [t]
            while prev[path[-1]] is not None:
                path.append(prev[path[-1]])
            if len(path) > 4:
                by_len.setdefault(len(path) - 1, []).append(path[::-1])
    out, lens = [], sorted(by_len)
    for _ in range(per_start if lens else 0):
        out.append((hyps, rng.choice(by_len[rng.choice(lens)])))
    return out


def walk_problem(job):
    from inner import use_types
    from search import two_way
    use_types()
    split, seed = job
    rng = random.Random(f"{split}{seed}")
    while True:
        s, hyps = random_start(rng)
        if canonical(s, []) in FAMOUS_STARTS or split_of(s, hyps) != split:
            continue
        rules, limit, t, seen = AXIOMS + hyps, size(s) + SLACK, s, {s}
        for _ in range(rng.randint(10, 24)):
            moves = {}
            for v, st in steps(t, rules, POOL):
                if size(v) <= limit and v not in seen:
                    moves.setdefault(st[0] + st[1], []).append(v)
            for junk in ("S3<-", "S4<-"):
                if junk in moves and rng.random() > .1 and len(moves) > 2:
                    del moves[junk]
            if not moves:
                break
            t = rng.choice(moves[rng.choice(sorted(moves))])
            seen.add(t)
        if t == s or not tidy(t) or size(t) > size(s) + 4:
            continue
        if two_way(s, t, rules, CONSTS, max(size(s), size(t)) + SLACK, 500)[0] is None:
            return (f"{split}-{seed}", hyps, s, t)


def main(parts, n_train=900, n_eval={"val": 80, "test": 150}):
    (HERE / "data").mkdir(exist_ok=True)
    for name in parts:
        with Pool(4) as pool:
            if name == "train":
                data = [x for part in pool.imap_unordered(tree_problems, range(n_train), 8) for x in part]
                data.sort(key=repr)
            else:
                data = pool.map(walk_problem, [(name, i) for i in range(n_eval[name])], 4)
        pickle.dump(data, open(HERE / "data" / f"{name}.pkl", "wb"))
        print(name, len(data))


if __name__ == "__main__":
    main(sys.argv[1:] or ["train", "val", "test"])
