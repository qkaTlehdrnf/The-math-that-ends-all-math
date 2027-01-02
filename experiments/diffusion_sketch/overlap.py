"""Which validation and test problems were (nearly) in the training data, and do the results hold without them?

python3 overlap.py          # writes overlap.md, about a minute

problems.py split (start, hypothesis) pairs up to renaming a, b, p, but took a.b = 0 and b.a = 0 for
different hypotheses. Another agent of this project (the diffusion team) found the leak.
  turned : equal after renaming and after writing a hypothesis the other way round
  order  : also x + y = y + x and x.y = y.x anywhere (stricter than the split ever promised)
"""
import io
import itertools
import json
import pickle

import numpy as np

import evaluate as ev
from problems import rename

OUT = io.StringIO()


def say(*a):
    print(*a)
    print(*a, file=OUT)


def turned(t): return ("dot", t[2], t[1]) if t[0] == "dot" else t


def ordered(t):
    if len(t) == 1 or isinstance(t, str): return t
    parts = [ordered(x) for x in t[1:]]
    return (t[0], *(sorted(parts, key=repr) if t[0] in ("dot", "+", "add", "vadd") else parts))


def key(s, hyps, strict):
    def side(t): return ordered(t) if strict else min(t, turned(t), key=repr)
    def one(m):
        h = [sorted((repr(side(rename(l, m))), repr(side(rename(r, m))))) for _, l, r in hyps]
        s2 = rename(s, m)
        return repr((ordered(s2) if strict else s2, sorted(h)))
    return min(one(dict(zip("abp", q))) for q in itertools.permutations("abp"))


def load(n): return pickle.load(open(ev.DATA / f"{n}.pkl", "rb"))


def main():
    train, test, val = load("train"), load("test"), load("val")
    starts = {(p[0], tuple(h)) for h, p in train}
    seen = {}
    for name, strict in (("turned", False), ("order", True)):
        known = {key(s, h, strict) for s, h in starts}
        for split, problems in (("test", test), ("val", val)):
            seen[split, name] = {n for n, h, s, t in problems if key(s, h, strict) in known or key(t, h, strict) in known}
            only = sum(key(s, h, strict) in known for _, h, s, _ in problems)
            say(f"- {split}, {name}: {len(seen[split, name])} of {len(problems)} ({only} by the start, the rest by the goal)")

    # were the settings chosen because of the leaked validation problems?
    lat = pickle.load(open(ev.DATA / "latent.pkl", "rb"))
    sk = ev.make_sketches(val, lat)
    jobs = [((i, v, g), p, 3000, sk[v][i], *ev.GRID[g]) for i, p in enumerate(val) for v in ev.VARIANTS for g in range(len(ev.GRID))]
    res, tuned = ev.run(jobs), json.load(open(ev.HERE / "tuned.json"))
    say("\nBest settings on the validation problems (weight, nearness):\n")
    for name, out in (("all", set()), ("turned", seen["val", "turned"]), ("order", seen["val", "order"])):
        score = {}
        for (i, v, g), ln, c, _ in res:
            if val[i][0] not in out: score.setdefault(v, {}).setdefault(g, []).append(np.log(c + 1) + (ln is None))
        best = {v: list(ev.GRID[min(x, key=lambda g: np.mean(x[g]))]) for v, x in score.items()}
        say(f"- without {name if out else 'nothing'} ({len(val) - len(out)} problems): {best}", "same as used" if best == {v: list(x) for v, x in tuned.items()} else "DIFFERENT from used")

    r, rng = json.load(open(ev.HERE / "results.json")), np.random.default_rng(0)
    for name, keep in (("all 150", lambda n: True), ("without turned", lambda n: n not in seen["test", "turned"]),
                       ("only turned", lambda n: n in seen["test", "turned"]), ("without order", lambda n: n not in seen["test", "order"])):
        names = [p[0] for p in test if keep(p[0])]
        logs = {v: np.log([x[n][1] + 1 for n in names]) for v, x in r.items()}
        say(f"\n{name}: {len(names)} problems\n\n| search | solved | geometric mean of terms made |\n| --- | --- | --- |")
        for v in r: say(f"| {v} | {sum(r[v][n][0] is not None for n in names)} | {np.exp(logs[v].mean()):.0f} |")
        say()
        for a, b in (("regression", "docking"), ("diffusion", "docking"), ("diffusion", "goal"), ("diffusion", "regression")):
            d = logs[a] - logs[b]
            bs = np.exp(rng.choice(d, (4000, len(d))).mean(1))
            say(f"- {a} / {b}: {np.exp(d.mean()):.2f} ({np.quantile(bs, .025):.2f} to {np.quantile(bs, .975):.2f})")
    open(ev.HERE / "overlap.md", "w").write("Written by overlap.py (AI agent).\n\n" + OUT.getvalue())


if __name__ == "__main__":
    main()
