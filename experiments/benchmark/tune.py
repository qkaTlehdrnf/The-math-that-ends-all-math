"""Choose the weight of goal nearness on random theorems, not on the
benchmark: random walks in the axioms of groups and commutative groups.

python3 tune.py
"""
import random
from math import exp, log
from multiprocessing import Pool

from common import AXIOMS, I, SLACK, search, size, steps
from mathlib_extract import CLASSES


def problem(seed):
    rng = random.Random(seed)
    rules = [(a, *AXIOMS[a]) for a in CLASSES[rng.choice(("Group", "CommGroup"))]]
    atoms = [("c_a",), ("c_b",), ("c_c",)]
    while True:
        t = rng.choice(atoms)
        for _ in range(rng.randint(1, 3)):
            u = rng.choice(atoms)
            u = ("i", u) if rng.random() < .3 else u
            t = rng.choice((("*", t, u), ("*", u, t), ("/", t, u)))
        s, seen = t, {t}
        for _ in range(rng.randint(6, 16)):
            nxt = [v for v, _ in steps(t, rules, atoms + [I]) if size(v) <= size(s) + SLACK and v not in seen]
            if not nxt:
                break
            t = rng.choice(nxt)
            seen.add(t)
        if size(t) <= size(s) + 4 and search(s, t, rules, 300, docking=False)[0] is None:
            return s, t, rules


def work(job):
    seed, w = job
    s, t, rules = problem(seed)
    p, made, sec = search(s, t, rules, 8000, "goal" if w else None, w, seconds=60)
    return w, p is not None, made


if __name__ == "__main__":
    weights = (0, 2.0, 5.0, 12.0)
    with Pool(4) as pool:
        rows = pool.map(work, [(i, w) for i in range(40) for w in weights], 2)
    for w in weights:
        r = [x for x in rows if x[0] == w]
        print(w, "solved", sum(x[1] for x in r), "/", len(r),
              "geometric mean terms", round(exp(sum(log(x[2]) for x in r) / len(r))))
