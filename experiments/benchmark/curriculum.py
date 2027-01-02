"""1000 already proved theorems, from easy to hard, each proof adding to the
stock that later proofs may use.

python3 curriculum.py        # writes runs/curriculum.json

168 problems from Mathlib (groups and relatives) and 832 implications from
the Equational Theories Project. Difficulty is measured, not guessed: in
round r every theorem still open gets the same small allowance, shorter
statements first; what is solved joins the stock; then the allowance is
multiplied by four. So "round 1" theorems are the easy ones.
Within a round each theorem is tried (1) directly with the stock, (2) from
the axioms alone, by joining formulas to each other until the goal follows
(join.py), and (3) by deriving intermediate theorems from the goal
(derive.py).
Theorems share a stock only where the axioms agree: Mathlib classes along
their inheritance, implications when they start from the same law.
"""
import json
import time
from multiprocessing import Pool

import join
from common import HERE, WEIGHT, load, schematic, search, size
from derive import solve
from compare import above, same
from terms import check_proof, is_var, positions, subst, variables

# terms per search, new formulas per joining, seconds per stage
ROUNDS = [(300, 15, 1.0), (1200, 60, 2.0), (4800, 240, 5.0), (19200, 4000, 15.0)]


def length(p):
    return sum(size(x) for x in (p["s"], p["t"])) + sum(size(x) for r in p["rules"] if r[0][0] == "h" for x in r[1:])


def group(problems):
    """Work through one family of problems that may share a stock."""
    stock, out, open_ = [], [], sorted(problems, key=length)
    spent = dict.fromkeys([p["id"] for p in problems], 0)

    def visible(p):
        """Only laws not already among the rules."""
        rules = list(p["rules"])
        for name, l, r, cls in stock:
            if (p["cls"] in above(cls) if "law" not in p else True) and not any(same((l, r), x[1:]) for x in rules):
                rules.append((name, l, r))
        return rules

    def add(p, l, r, source):
        if "law" in p or not any(same((l, r), x[1:3]) and p["cls"] in above(x[3]) for x in stock):
            name = f"T{len(stock)}"
            stock.append((name, l, r, p["cls"]))
            out.append(dict(kind="stock", name=name, l=l, r=r, **source))

    for k, (effort, formulas, seconds) in enumerate(ROUNDS, 1):
        left = []
        for p in open_:
            t0, rules = time.time(), visible(p)
            proof, made, _ = search(p["s"], p["t"], rules, effort, "goal", WEIGHT, seconds=seconds)
            lem, way, joined = [], "direct", 0
            if proof is None:
                proof, new, joined, _ = join.solve(p, seconds, 120 if k == 4 else 40, limit=formulas)
                proof, lem, way = (*as_lemmas(proof, new), "joined") if proof is not None else (None, [], "")
            if proof is None:
                q = dict(p, rules=rules)
                proof, lem, n, _ = solve(q, 3 * effort, seconds, top=effort)
                made, way = made + n, "derived"
            spent[p["id"]] += made
            if proof is None:
                left.append(p)
                continue
            if not check_all(p, rules, proof, lem):
                raise SystemExit("bad proof " + p["id"])
            out.append(dict(kind="solved", id=p["id"], name=p["name"], cls=p["cls"], round=k, way=way, rules=[x for x in rules if x[0] in used(proof, lem)],
                            proof=proof, lemmas=lem, made=spent[p["id"]], sec=round(time.time() - t0, 2)))
            given = needs_given(lem)
            for i, (e, *_) in enumerate(lem):
                if e not in given:
                    add(p, *e, dict(of=p["id"], lemma=i))
            if not p["hyps"]:
                add(p, *map(schematic, p["goal"]), dict(of=p["id"], lemma=None))
        open_ = left
        if len(problems) > 100:
            print(f"round {k}: {len(left)} of {len(problems)} still open", flush=True)
    out += [dict(kind="open", id=p["id"], name=p["name"], cls=p["cls"], made=spent[p["id"]]) for p in open_]
    return out


def needs_given(lem):
    """Intermediate formulas that speak of the goal's own a, b, ... or rest
    on its hypotheses. They may not leave this problem."""
    out = set()
    for e, _, _, q in lem:
        own = any(len(u) == 1 and u[0] != "1" for side in e for _, u in positions(side) if not is_var(u))
        if own or any(n in out or n[0][0] == "h" and isinstance(n, str) for n, *_ in q):
            out.add(e)
    return out


def used(proof, lem):
    return {n for q in [proof, *(x[3] for x in lem)] for n, *_ in q}


def as_lemmas(proof, new):
    """join.py keeps variables in its proofs; here they become constants
    c_x0, ... as in derive.py, and a formula is its own name."""
    name = {n: (l, r) for n, l, r, _ in new}
    fix = lambda t: subst(t, {v: ("c_" + v,) for v in variables(t)})
    steps = lambda q: [(name.get(n, n), d, path, {k: fix(v) for k, v in s.items()}) for n, d, path, s in q]
    return steps(proof), [((l, r), fix(l), fix(r), steps(q)) for _, l, r, q in new]


def check_all(p, rules, proof, lem):
    rules = list(rules)
    for e, s, t, q in lem:
        if not check_proof(s, t, q, rules):
            return False
        rules.append((e, *e))
    return check_proof(p["s"], p["t"], proof, rules)


def main():
    groups = [load("mathlib")]
    laws = {}
    for p in load("magma416"):
        laws.setdefault(p["name"].split(" ")[0], []).append(p)
    groups += sorted(laws.values(), key=len, reverse=True)
    t0, rows = time.time(), []
    with Pool(4) as pool:
        for i, part in enumerate(pool.imap_unordered(group, groups, 1), 1):
            rows += part
            if i % 50 == 0:
                print(f"{i}/{len(groups)} families", sum(r["kind"] == "solved" for r in rows), "solved",
                      sum(r["kind"] == "open" for r in rows), "open", f"{time.time() - t0:.0f}s", flush=True)
    (HERE / "runs" / "curriculum.json").write_text(json.dumps(rows))
    for part in ("mathlib", "magma"):
        got = [r for r in rows if r["kind"] == "solved" and r["id"].startswith(part)]
        n = len(got) + sum(r["kind"] == "open" and r["id"].startswith(part) for r in rows)
        print(part, len(got), "/", n, "by round", [sum(r["round"] == k for r in got) for k in (1, 2, 3, 4)])


if __name__ == "__main__":
    main()
