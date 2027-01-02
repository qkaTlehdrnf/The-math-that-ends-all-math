"""Round 1, after the test: would another method have done better?

    python3 proofs/method/after_test.py run        # same budget, every method
    python3 proofs/method/after_test.py diagnose   # NOT a result, see below
        # repeat each until it prints left: 0 (about a minute a time)
    python3 proofs/method/after_test.py report     # tables from after_test.json

`run` gives the 16 true test cases to every method compared before the test,
through compare.solve: same rules, SLACK, 20,000 terms and counting unit.
The row "frozen" is copied from proofs/round1/results.json (the 증명부 run).

`diagnose` was thought of after the test cases and their failures were seen.
It changes the budget, or adds the LEMMAS the 규칙부 had already derived, to
learn why so little was solved. Nothing in it counts as a test score, and the
frozen method (round1.py) is not changed by it.

Made by the Claude agent of the methodology team (방법론팀).
"""
import json
import signal
import sys
import time
from multiprocessing import Pool

import numpy as np

import compare  # puts cases/ and rules/ first on the path
from compare import HERE, METHODS, ROOT, RULES, sketch_search
from load import load, read
from round1 import LEMMAS  # rules/round1.py

OUT = HERE / "after_test.json"
BUDGET, BIG = 20_000, 100_000
SEARCHES = [("two-way", 3)] + [(m, k) for k in (6, 3) for m in METHODS[1:]]


def cases(path):
    kinds = {c["id"]: c["kind"] for c in read(path)}
    return {p[0].split()[0]: p for p in load(path) if kinds[p[0].split()[0]] == "true"}


TEST, PRACTICE = cases("round1/test.json"), cases("round1/practice.json")


def frozen():
    rows = json.loads((ROOT / "proofs/round1/results.json").read_text())["results"]
    return {r["id"]: r for r in rows if r["kind"] == "true"}


def flat(t):
    """The term with the order and grouping of + and the order of dot forgotten."""
    if t[0] == "+":
        out, todo = [], list(t[1:])
        while todo:
            x = todo.pop()
            if x[0] == "+":
                todo += x[1:]
            else:
                out.append(flat(x))
        return ("+",) + tuple(sorted(out, key=repr))
    xs = tuple(flat(x) for x in t[1:])
    return (t[0],) + (tuple(sorted(xs, key=repr)) if t[0] == "dot" else xs)


def _job(job):
    import torch
    torch.set_num_threads(1)
    part, extra, case, method, price, budget = job
    problem = (TEST if case in TEST else PRACTICE)[case]
    added = [r for r in LEMMAS if extra == "all" or r[0] == extra]
    compare.RULES = RULES + added  # solve() reads it; only this process
    kept, real = set(), sketch_search.size
    if part == "order":  # watch which terms are kept, without changing anything
        limit = max(real(problem[2]), real(problem[3])) + sketch_search.SLACK

        def size(t):
            n = real(t)
            if n <= limit:
                kept.add(t)
            return n
        sketch_search.size = size
    signal.signal(signal.SIGALRM, compare._stop)
    signal.alarm(400)
    t0, late = time.time(), False
    try:
        proof, made = compare.solve(problem, method, price, budget)
    except TimeoutError:
        proof, made, late = None, budget, True
    finally:
        signal.alarm(0)
        sketch_search.size = real
    row = {"part": part, "extra": extra, "case": case, "method": method, "price": price,
           "budget": budget, "steps": None if proof is None else len(proof), "terms": made,
           "rules": sorted({x[0] for x in proof or []} & {r[0] for r in RULES + LEMMAS}),
           "seconds": round(time.time() - t0, 2), "timeout": late}
    if part == "order":
        row |= {"kept": len(kept), "up_to_order": len({flat(t) for t in kept})}
    return row


def key(r):
    return tuple(r[k] for k in ("part", "extra", "case", "method", "price", "budget"))


def jobs_diagnose():
    open_cases = [c for c, r in frozen().items() if not r["solved"]]
    two = ("docking", "goal")
    out = [("order", "", c, m, 6, BUDGET) for c in TEST for m in two]
    out += [("lemmas", "all", c, m, 6, BUDGET) for c in TEST for m in two]
    out += [("lemmas", "all", c, m, 6, BUDGET) for c in PRACTICE for m in two]
    out += [("one lemma", n, c, m, 6, BUDGET) for n, _, _ in LEMMAS for c in TEST for m in two]
    out += [("budget", "", c, m, 6, BIG) for c in open_cases for m in two]
    return out + [("lemmas+budget", "all", c, m, 6, BIG) for c in open_cases for m in two]


def go(jobs, seconds=50):
    rows = json.loads(OUT.read_text()) if OUT.exists() else []
    have = {key(r) for r in rows}
    todo = [j for j in jobs if j not in have]
    t0, n = time.time(), 0
    with Pool(4) as pool:
        while n < len(todo) and time.time() - t0 < seconds:
            rows += pool.map(_job, todo[n:n + 8], 1)
            n += 8
    OUT.write_text("[\n" + ",\n".join(json.dumps(r) for r in rows) + "\n]\n")
    print("left:", max(0, len(todo) - n))


def report():
    rows = json.loads(OUT.read_text())
    short = lambda c: c[3:]
    print("timeouts:", sum(r["timeout"] for r in rows))

    def line(name, got, n=16):
        """got: case -> terms, only for the solved"""
        cost = [got.get(c, BUDGET) for c in TEST]
        print(f"| {name} | {len(got)}/{n} | {np.exp(np.mean(np.log(np.array(cost) + 1))):.0f} | "
              + ", ".join(f"{short(c)} {t}" for c, t in got.items()) + " |")

    print("\nSAME BUDGET\n| method | solved | geo mean | which (terms) |\n| --- | --- | --- | --- |")
    line("frozen", {c: r["terms_total"] for c, r in frozen().items() if r["solved"]})
    for m, k in SEARCHES:
        rs = [r for r in rows if r["part"] == "test" and (r["method"], r["price"]) == (m, k)]
        assert len(rs) == 16, (m, k, len(rs))
        line(f"{m} {k}", {r["case"]: r["terms"] for r in rs if r["steps"] is not None})

    print("\nDIAGNOSIS, seen after the test")
    for part in ("budget", "lemmas", "lemmas+budget", "one lemma"):
        groups = dict.fromkeys((r["extra"], r["method"]) for r in rows if r["part"] == part)
        for g in groups:
            rs = [r for r in rows if r["part"] == part and (r["extra"], r["method"]) == g]
            for name, where in (("test", TEST), ("practice", PRACTICE)):
                x = [r for r in rs if r["case"] in where]
                if x:
                    print(part, *g, name, f"{sum(r['steps'] is not None for r in x)}/{len(x)}",
                          {short(r["case"]): (r["terms"], r["rules"]) for r in x if r["steps"] is not None})
    print("\nkept terms per term that differs by more than order (unsolved only)")
    for m in ("docking", "goal"):
        x = {short(r["case"]): r["kept"] / r["up_to_order"] for r in rows
             if r["part"] == "order" and r["method"] == m and r["steps"] is None}
        print(m, f"median {np.median(list(x.values())):.1f}", {c: round(v, 1) for c, v in x.items()})


if __name__ == "__main__":
    what = sys.argv[1]
    if what == "run":
        go([("test", "", c, m, k, BUDGET) for c in TEST for m, k in SEARCHES])
    elif what == "diagnose":
        go(jobs_diagnose())
    else:
        report()
