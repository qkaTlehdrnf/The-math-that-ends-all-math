"""Compare search methods on practice cases only (round 1).

    python3 proofs/method/compare.py generate   # write generated.json
    python3 proofs/method/compare.py run A      # A: 3 | 6  (price of skeleton-0 pieces);
                                               # repeat until it prints left: 0
    python3 proofs/method/compare.py report     # tables from results.json

Every method gets the same rules, size limit, budget and counting unit
(distinct new terms kept, per side). A proof counts only if check_proof accepts
it and it took at most BUDGET terms; an unsolved case costs BUDGET.

Decision rule, written before the first run:
 1. Simplest first: docking, goal, line, regression, diffusion. A more complex
    method replaces a simpler one only if it solves no fewer true practice cases
    and, on the generated cases, either solves more (two-sided sign test
    p < 0.05) or costs less (95% bootstrap interval of the ratio below 1).
 2. Price 6 replaces price 3 by the same test, for the same method.
 3. Splitting the budget between two methods is adopted only if it solves more
    in total and no fewer in either set.

Made by the Claude agent of the methodology team (방법론팀).
"""
import json
import pickle
import signal
import sys
import time
from math import comb
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent / "diffusion"), str(ROOT / "cases"), str(ROOT / "rules")]
import numpy as np  # noqa: E402
from sketch import EXP, sketches, latent, tuned  # noqa: E402
import search as plain  # noqa: E402
import sketch_search  # noqa: E402
from inner import AXIOMS, CONSTS, use_types  # noqa: E402
from load import load, read  # noqa: E402
from round1 import RULES, SLACK  # noqa: E402  (rules/round1.py)
from terms import check_proof, size  # noqa: E402

use_types()
sketch_search.SLACK = SLACK
BUDGET, SECONDS = 20_000, 60
METHODS = ["two-way", "docking", "goal", "line", "regression",
           "diffusion#0", "diffusion#1", "diffusion#2"]


def solve(problem, method, price=3, budget=BUDGET):
    """(proof or None, terms made). method may end in #sketch-seed."""
    _, hyps, s, t = problem
    given = RULES + list(hyps)
    kind, _, seed = method.partition("#")
    if s == t:
        return [], 0
    if kind == "two-way":
        proof, made = plain.two_way(s, t, AXIOMS + given, CONSTS,
                                    max(size(s), size(t)) + SLACK, budget)
    else:
        prices = {**sketch_search.PRICES, 0: price}
        guide = () if kind == "docking" else (
            latent(), sketches([problem], kind, int(seed or 0))[0], *tuned()[kind])
        proof, made = sketch_search.search(s, t, given, budget, *guide, prices=prices)
    if made > budget:
        proof = None
    if proof is not None and not check_proof(s, t, proof, AXIOMS + given):
        raise AssertionError(f"check_proof rejected {problem[0]}")
    return proof, made


def _stop(*_):
    raise TimeoutError


def _job(job):
    import torch
    torch.set_num_threads(1)
    group, problem, method, price = job
    signal.signal(signal.SIGALRM, _stop)
    signal.alarm(SECONDS)
    t0 = time.time()
    try:
        proof, made = solve(problem, method, price)
        late = False
    except TimeoutError:
        proof, made, late = None, BUDGET, True
    finally:
        signal.alarm(0)
    return {"group": group, "case": problem[0], "method": method, "price": price,
            "steps": None if proof is None else len(proof), "terms": made,
            "rules": sorted({x[0] for x in proof or []} & {r[0] for r in RULES}),
            "seconds": round(time.time() - t0, 2), "timeout": late}


def tup(x):
    return tuple(tup(y) for y in x) if isinstance(x, list) else x


def problems():
    kinds = {c["id"]: c["kind"] for c in read("round1/practice.json")}
    out = [("false" if kinds[p[0].split()[0]] == "false" else "true", p) for p in load()]
    for g, ps in json.loads((HERE / "generated.json").read_text()).items():
        out += [(g, (n, [(h[0], tup(h[1]), tup(h[2])) for h in hs], tup(s), tup(t)))
                for n, hs, s, t in ps]
    return out


def generate(n=100):
    """val: experiment 6's tuning problems (the sketch weights were picked on
    them). fresh: new ones from the same generator, used for nothing before."""
    from problems import canonical, walk_problem
    from seen import seen
    val = pickle.load(open(EXP / "data" / "val.pkl", "rb"))
    with Pool(4) as pool:
        fresh = pool.map(walk_problem, [("val", 1000 + i) for i in range(n)], 1)
    had, out = set(), {}
    for g, ps in (("val", val), ("fresh", fresh)):
        out[g] = []
        for p in ps:
            key = canonical(("=", p[2], p[3]), p[1])
            if key not in had and not seen(p):
                out[g].append(p)
            had.add(key)
        print(g, len(ps), "made,", len(out[g]), "kept")
    (HERE / "generated.json").write_text(json.dumps(out) + "\n")


def run(price, seconds=50):
    """Works for about a minute, saves, and can be called again to go on."""
    path = HERE / "results.json"
    rows = json.loads(path.read_text()) if path.exists() else []
    have = {(r["group"], r["case"], r["method"], r["price"]) for r in rows}
    jobs = [(g, p, m, price) for g, p in problems() for m in METHODS
            if not (m == "two-way" and price != 3)]  # two-way has no prices
    todo = [j for j in jobs if (j[0], j[1][0], j[2], j[3]) not in have]
    t0 = time.time()
    with Pool(4) as pool:
        for i in range(0, len(todo), 32):
            if time.time() - t0 > seconds:
                break
            rows += pool.map(_job, todo[i:i + 32], 1)
        else:
            i = len(todo)
    path.write_text("[\n" + ",\n".join(json.dumps(r, ensure_ascii=False) for r in rows) + "\n]\n")
    print("left:", len(todo) - i if todo else 0)


def sign_p(a, b):
    n = a + b
    return min(1.0, 2 * sum(comb(n, i) for i in range(min(a, b) + 1)) / 2 ** n) if n else 1.0


def report():
    rows = json.loads((HERE / "results.json").read_text())
    groups = ("true", "val", "fresh")
    R = {}
    for r in rows:
        ok = r["steps"] is not None
        R.setdefault((r["method"], r["price"]), {})[r["group"], r["case"]] = (ok, r["terms"] if ok else BUDGET, r["seconds"])
    print("timeouts:", sum(r["timeout"] for r in rows), " false statements proved:",
          sum(r["group"] == "false" and r["steps"] is not None for r in rows))
    print("\n| method | price |" + "".join(f" {g} solved | terms (geo mean) |" for g in groups) + " mean s |\n" + "| --- " * 9 + "|")
    for (m, k), d in R.items():
        cells = ""
        for g in groups:
            x = [v for (gg, _), v in d.items() if gg == g]
            cells += f" {sum(v[0] for v in x)}/{len(x)} | {np.exp(np.mean([np.log(v[1] + 1) for v in x])):.0f} |"
        print(f"| {m} | {k} |{cells} {np.mean([v[2] for v in d.values()]):.2f} |")

    def compare(a, b):
        keys = [q for q in R[a] if q[0] in ("val", "fresh")]
        tr = [q for q in R[a] if q[0] == "true"]
        for label, ks in (("generated", keys), ("fresh only", [q for q in keys if q[0] == "fresh"])):
            win = sum(R[a][q][0] and not R[b][q][0] for q in ks)
            lose = sum(R[b][q][0] and not R[a][q][0] for q in ks)
            d = np.array([np.log(R[a][q][1] + 1) - np.log(R[b][q][1] + 1) for q in ks])
            bs = np.exp(np.random.default_rng(0).choice(d, (4000, len(d))).mean(1))
            print(f"- {a} vs {b} [{label}]: only first {win}, only second {lose}, p={sign_p(win, lose):.3f}; "
                  f"terms x{np.exp(d.mean()):.2f} ({np.quantile(bs, .025):.2f} to {np.quantile(bs, .975):.2f}); "
                  f"cheaper {sum(d < 0)}, dearer {sum(d > 0)}")
        print(f"    true cases solved {sum(R[a][q][0] for q in tr)} vs {sum(R[b][q][0] for q in tr)}")
    print()
    for k in (3, 6):
        if ("docking", k) not in R:
            continue
        compare(("docking", k), ("two-way", 3))
        for m in ("goal", "line", "regression", "diffusion#0"):
            compare((m, k), ("docking", k))
        compare(("regression", k), ("goal", k))
        for s in range(3):
            compare((f"diffusion#{s}", k), ("regression", k))
            compare((f"diffusion#{s}", k), ("goal", k))
    if ("docking", 6) in R:
        for m in METHODS[1:]:
            compare((m, 6), (m, 3))

    print("\ntrue cases, terms (- = not solved)")
    names = [q for q in next(iter(R.values())) if q[0] == "true"]
    for (m, k), d in R.items():
        print(f"{m:12} {k}", " ".join(f"{q[1].split()[0][3:]}:{d[q][1] if d[q][0] else '-'}" for q in names))

    print("\ntwo methods, 10,000 terms each (solved true / val / fresh)")
    keys = list(R)
    out = []
    for i, a in enumerate(keys):
        for b in keys[i + 1:]:
            got = [sum(any(R[m][q][0] and R[m][q][1] <= BUDGET // 2 for m in (a, b))
                       for q in R[a] if q[0] == g) for g in groups]
            out.append((sum(got), got, a, b))
    for x in sorted(out, key=lambda x: -x[0])[:12]:
        print(x)


if __name__ == "__main__":
    {"generate": generate, "run": lambda: run(int(sys.argv[2])), "report": report}[sys.argv[1]]()
