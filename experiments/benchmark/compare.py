"""Run every searcher on every benchmark problem.

python3 compare.py search     # our searches, writes runs/search.json (proofs included)
python3 compare.py lemmas     # Mathlib again, reusing theorems solved earlier
python3 compare.py direction  # plain search from the axioms only / from the goal only
python3 compare.py derive     # intermediate theorems drawn from the goal (derive.py)
python3 compare.py join       # formulas joined to each other (join.py)
EPROVER=path/to/eprover python3 compare.py fresh    # join and E on 400 unseen implications
EPROVER=path/to/eprover python3 compare.py eprover    # E prover, for comparison
"""
import heapq
import json
import os
import subprocess
import sys
import time
from multiprocessing import Pool

from itertools import product

from common import SLACK, HERE, WEIGHT, leaves, load, search, size, steps
from terms import subst, variables

BUDGET, SECONDS = 30000, 10.0
EPROVER = os.environ.get("EPROVER", "eprover")
METHODS = {"two-way": dict(docking=False), "docking": {},
           "docking + goal": dict(guide="goal", weight=WEIGHT)}


def work(job):
    p, method = job
    from terms import check_proof
    proof, made, sec = search(p["s"], p["t"], p["rules"], BUDGET, seconds=SECONDS, **METHODS[method])
    if proof is not None:
        assert check_proof(p["s"], p["t"], proof, p["rules"])
    return p["id"], method, dict(proof=proof, made=made, sec=round(sec, 2))


def tptp(p):
    names = {"*": "mul", "/": "div", "i": "inv", "1": "one"}

    def f(t):
        if isinstance(t, str):
            return t.upper()
        h = names.get(t[0], t[0])
        return h + (f"({','.join(map(f, t[1:]))})" if len(t) > 1 else "")
    out = [f"cnf(a{k}, axiom, {f(l)} = {f(r)})." for k, (_, l, r) in enumerate(p["rules"])]
    return "\n".join(out + [f"cnf(goal, negated_conjecture, {f(p['s'])} != {f(p['t'])})."])


def eprover(p):
    t0 = time.time()
    r = subprocess.run([EPROVER, "--auto", "--silent", "--cpu-limit=10"], input=tptp(p),
                       capture_output=True, text=True).stdout
    status = next((x.split("status ")[1].split()[0] for x in r.splitlines() if "SZS status" in x), "none")
    return p["id"], "E", dict(solved=status == "Unsatisfiable", status=status, sec=round(time.time() - t0, 2))


def direction(job):
    """Whole equations are rewritten, nothing guides the order but length.
    axioms: start from the axioms and hypotheses (variables filled with the
    goal's constants), stop when the goal equation appears.
    goal: start from the goal equation, stop when both sides are equal."""
    p, way = job
    t0, rules, pool = time.time(), p["rules"], leaves(p["s"], p["t"], *(x for r in p["rules"] for x in r[1:]))
    limit = max(size(p["s"]), size(p["t"])) + SLACK
    goal = ("=", p["s"], p["t"])
    if way == "goal":
        start = [goal]
    else:
        start = [("=", c, c) for c in pool]
        for _, l, r in rules:
            vs = sorted(variables(l) | variables(r))
            start += [("=", subst(l, m), subst(r, m)) for m in
                      (dict(zip(vs, f)) for f in product(pool, repeat=len(vs)))]

    def won(e):
        return e[1] == e[2] if way == "goal" else e in (goal, ("=", p["s"], p["t"])[:1] + goal[:0:-1])
    seen, queue, made, k, solved = set(start), list(start), len(start), 0, any(map(won, start))
    while not solved and k < len(queue) and made < BUDGET and time.time() - t0 < 1.5:          # seconds
        for v, _ in steps(queue[k], rules, pool):
            if v[0] == "=" and v not in seen and max(size(v[1]), size(v[2])) <= limit:
                seen.add(v)
                queue.append(v)
                made += 1
                if won(v):
                    solved = True
                    break
        k += 1
    return p["id"], way + " only", dict(solved=solved, made=made, sec=round(time.time() - t0, 2))


def derived(p):
    from derive import solve
    proof, lem, made, sec = solve(p, BUDGET, 30.0)
    return p["id"], "derive", dict(proof=proof, lemmas=lem, made=made, sec=round(sec, 2))


def joined(p):
    import join
    proof, new, made, sec = join.solve(p, SECONDS, 120)
    return p["id"], "join", dict(solved=proof is not None, needed=len(new), made=made, sec=round(sec, 2))


# Theorems of the left class also hold in every class on the right.
EXTENDS = {
    "Semigroup": ["CommSemigroup", "Monoid"], "CommSemigroup": ["CommMonoid"],
    "MulOneClass": ["Monoid"], "Monoid": ["CommMonoid", "DivInvMonoid"], "CommMonoid": ["DivisionCommMonoid"],
    "InvolutiveInv": ["DivisionMonoid"], "DivInvMonoid": ["DivInvOneMonoid"],
    "DivInvOneMonoid": ["DivisionMonoid"], "DivisionMonoid": ["DivisionCommMonoid", "Group"],
    "DivisionCommMonoid": ["CommGroup"], "Group": ["CommGroup"], "CommGroup": [],
}


def above(c):
    out, todo = set(), [c]
    while todo:
        c = todo.pop()
        if c not in out:
            out.add(c)
            todo += EXTENDS[c]
    return out


def in_order(probs):
    return sorted(probs, key=lambda p: (not p["file"].endswith("Group/Defs.lean"),
                                        not p["file"].endswith("Group/Basic.lean")))


def same(a, b):
    """Equal up to renaming variables."""
    def key(l, r):
        m = {}

        def f(t):
            return m.setdefault(t, f"x{len(m)}") if isinstance(t, str) else (t[0],) + tuple(map(f, t[1:]))
        return f(l), f(r)
    return key(*a) == key(*b) or key(*a) == key(b[1], b[0])


def lemmas(guide):
    """One pass in our file order (Defs first, then Basic, then the rest).
    A lemma is an unconditional theorem this same pass has already solved."""
    from common import schematic
    probs = in_order(load("mathlib"))
    known, out = [], []
    for p in probs:
        rules = list(p["rules"])
        goal = tuple(map(schematic, p["goal"]))
        for name, l, r, cls in known:
            if p["cls"] in above(cls) and not any(same((l, r), x[1:]) for x in rules):
                rules.append((name, l, r))
        from terms import check_proof
        proof, made, sec = search(p["s"], p["t"], rules, BUDGET, seconds=SECONDS, **METHODS[guide])
        if proof is not None:
            assert check_proof(p["s"], p["t"], proof, rules)
            if not p["hyps"]:
                known.append((p["id"], *goal, p["cls"]))
        out.append([p["id"], guide + " + lemmas",
                    dict(proof=proof, made=made, sec=round(sec, 2), rules=rules, cls=p["cls"])])
    return out


def main(what):
    probs = load("magma_fresh") if what == "fresh" else load("mathlib") + load("magma")
    with Pool(4) as pool:
        if what == "search":
            rows = pool.map(work, [(p, m) for p in probs for m in METHODS], 1)
        elif what == "lemmas":
            rows = [x for part in pool.map(lemmas, ["docking", "docking + goal"], 1) for x in part]
        elif what == "direction":
            rows = pool.map(direction, [(p, w) for p in probs for w in ("axioms", "goal")], 1)
        elif what == "fresh":
            rows = pool.map(joined, probs, 1) + pool.map(eprover, probs, 1)
        elif what == "join":
            rows = pool.map(joined, probs, 1)
        elif what == "derive":
            rows = pool.map(derived, probs, 1)
        else:
            rows = pool.map(eprover, probs, 1)
    (HERE / "runs").mkdir(exist_ok=True)
    (HERE / "runs" / f"{what}.json").write_text(json.dumps(rows))
    for m in sorted({r[1] for r in rows}):
        for part in ("mathlib", "magma"):
            r = [x for x in rows if x[1] == m and x[0].startswith(part)]
            if r:
                print(part, m, sum(x[2].get("solved", x[2].get("proof") is not None) for x in r), "/", len(r))


if __name__ == "__main__":
    main(sys.argv[1])
