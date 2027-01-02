"""Find which rule instances add up to the goal.

python3 solve.py       # writes results.json and prints a table

1. Backwards: look at the atoms of the goal, and list every rule instance
   one of whose terms fits an atom (anywhere inside it). Their other atoms
   are looked at next, and so on, round by round.
2. After each round ask by exact linear algebra (fractions) whether the
   goal is a sum of the instances found so far.
3. Remove instances one by one as long as the rest still suffices. What is
   left is sufficient, and no single one of it can be dropped.
Theorems are tried with little effort first; what is proved becomes a rule
for the others.
"""
import json
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

from geometry import THEOREMS, VARS, all_rules, kind, parse

HERE = Path(__file__).resolve().parent


def match(pat, t, s):
    if isinstance(pat, str):
        if kind(t) != VARS[pat]:
            return False
        return s.setdefault(pat, t) == t
    return pat[0] == t[0] and len(pat) == len(t) and all(match(a, b, s) for a, b in zip(pat[1:], t[1:]))


def subst(t, s):
    return s[t] if isinstance(t, str) else (t[0], *(subst(a, s) for a in t[1:]))


def places(t, path=()):
    yield path, t
    if isinstance(t, str):
        return
    for i, a in enumerate(t[1:], 1):
        yield from places(a, (*path, i))


def put(t, path, new):
    return new if not path else (*t[:path[0]], put(t[path[0]], path[1:], new), *t[path[0] + 1:])


def variables(t, out=None):
    out = set() if out is None else out
    if isinstance(t, str):
        out.add(t)
    else:
        for a in t[1:]:
            variables(a, out)
    return out


def size(t):
    return 1 + sum(map(size, t[1:]))


def vector(poly):
    v = {}
    for c, a in poly:
        v[a] = v.get(a, 0) + c
    return {a: c for a, c in v.items() if c}


def touching(atom, rules, limit):
    """All rule instances that have `atom` as one of their terms."""
    for path, u in places(atom):
        for name, poly in rules.items():
            every = set().union(*(variables(a) for _, a in poly))
            for _, pat in poly:
                s = {}
                if match(pat, u, s) and set(s) == every:
                    terms = [(c, put(atom, path, subst(a, s))) for c, a in poly]
                    if all(size(a) <= limit for _, a in terms):
                        yield name, s, atom, path, terms


class Span:
    """Exact elimination that remembers how each row was built."""
    def __init__(self):
        self.rows = {}                       # leading atom -> (vector, how)

    def reduce(self, v, how):
        v, how = dict(v), dict(how)
        todo = [a for a in v if a in self.rows]
        while todo:
            a = todo.pop()
            c = v.get(a)
            if not c:
                continue
            row, h = self.rows[a]
            for b, x in row.items():
                y = v.get(b, 0) - c * x
                if y:
                    v[b] = y
                    if b in self.rows and b != a:
                        todo.append(b)
                else:
                    v.pop(b, None)
            for b, x in h.items():
                how[b] = how.get(b, 0) - c * x
        return v, {k: x for k, x in how.items() if x}

    def add(self, v, label):
        v, how = self.reduce({a: Fraction(c) for a, c in v.items()}, {label: Fraction(1)})
        if not v:
            return False
        lead = max(v, key=lambda a: (size(a), repr(a)))
        c = v[lead]
        self.rows[lead] = {a: x / c for a, x in v.items()}, {k: x / c for k, x in how.items()}
        return True

    def express(self, goal):
        v, how = self.reduce({a: Fraction(c) for a, c in goal.items()}, {})
        return None if v else {k: -x for k, x in how.items()}


def combine(goal, pool):
    """pool: list of vectors. Coefficients of the goal, or None."""
    sp = Span()
    for i, v in enumerate(pool):
        sp.add(v, i)
    return sp.express(goal)


def prove(goal, rules, rounds, limit, seconds):
    t0, g = time.time(), vector(goal)
    found, seen, looked, sp = [], set(), set(), Span()
    todo = list(g)
    for r in range(1, rounds + 1):
        new = []
        for atom in todo:
            looked.add(atom)
            for inst in touching(atom, rules, limit):
                v = vector(inst[4])
                key = frozenset(v.items())
                if not v or key in seen or frozenset((a, -c) for a, c in key) in seen:
                    continue
                seen.add(key)
                sp.add(v, len(found))
                found.append(inst)
                new += [a for a in v if a not in looked]
            if time.time() - t0 > seconds:
                return None, len(found), r
        how = sp.express(g)
        if how is not None:
            return minimal(g, [found[i] for i in how]), len(found), r
        todo = list(dict.fromkeys(new))
        if not todo:
            break
    return None, len(found), r


def minimal(g, start, tries=12):
    """Drop instances while the goal stays reachable: longest first, then
    in random orders; keep the smallest result."""
    rng, best = random.Random(0), None
    for k in range(tries):
        used, order = start, sorted(start, key=lambda i: -sum(size(a) for _, a in i[4]))
        if k:
            rng.shuffle(order)
        for inst in order:
            if inst not in used:
                continue
            rest = [i for i in used if i is not inst]
            how = combine(g, [vector(i[4]) for i in rest])
            if how is not None:
                used = [rest[i] for i in sorted(how)]
        if best is None or len(used) < len(best):
            best = used
    used = best
    how = combine(g, [vector(i[4]) for i in used])
    assert set(how) == set(range(len(used)))
    return [(how[i], used[i]) for i in range(len(used))]


def check(goal, proof):
    """Add the vectors up again, independently of the search."""
    total = {}
    for c, (_, _, _, _, terms) in proof:
        for x, a in terms:
            total[a] = total.get(a, 0) + c * x
    return {a: c for a, c in total.items() if c} == vector(goal)


def as_rule(goal, fixed=()):
    """The constants X, Y, ... of a theorem become variables, except the
    ones its hypotheses speak about."""
    names, free = {}, {"V": list("xyzw"), "F": list("fh"), "T": list("rstu"), "W": list("pq")}

    def f(t):
        if len(t) == 1 and t[0] in fixed:
            return t
        if len(t) == 1:
            return names.setdefault(t[0], None) or names.update({t[0]: free[kind(t)].pop(0)}) or names[t[0]]
        return (t[0], *map(f, t[1:]))
    return [(c, f(a)) for c, a in goal]


STAGES = [(2, 9, 2), (3, 9, 5), (4, 11, 20), (6, 11, 60)]      # rounds, atom size, seconds


def main():
    stock, done = {}, {}
    only = sys.argv[1:]
    todo = [t for t in THEOREMS if not only or t[0] in only]
    for k, (rounds, limit, seconds) in enumerate(STAGES, 1):
        left = []
        for name, title, names, hyps, goal_text in sorted(todo, key=lambda t: len(parse(t[4]))):
            goal = parse(goal_text)
            extra = {n: p for n, (p, family, h) in stock.items() if family <= set(names) and h.items() <= hyps.items()}
            rules = {**all_rules(names), **{n: parse(h) for n, h in hyps.items()}, **extra}
            big = max(limit, max(size(a) for _, a in goal) + 2)
            t0 = time.time()
            proof, made, r = prove(goal, rules, rounds, big, seconds)
            sec = time.time() - t0
            if proof is None:
                left.append((name, title, names, hyps, goal_text))
                print(f"  stage {k} {name}: open, {made} instances, {sec:.1f}s", flush=True)
                continue
            assert check(goal, proof)
            fixed = {u[0] for h in hyps.values() for _, a in parse(h) for _, u in places(a) if not isinstance(u, str) and len(u) == 1}
            stock[name] = as_rule(goal, fixed), set(names), hyps
            done[name] = dict(name=name, title=title, stage=k, hyps=hyps, goal=goal_text, rounds=r, instances=made, sec=round(sec, 2),
                              proof=[[str(c), n, s, atom, path, terms] for c, (n, s, atom, path, terms) in proof])
            print(f"stage {k} {name}: {len(proof)} instances of {sorted({n for _, (n, *_) in proof})}, tried {made}, {sec:.2f}s", flush=True)
        todo = left
    (HERE / "results.json").write_text(json.dumps(dict(done=list(done.values()), open=[t[0] for t in todo]), ensure_ascii=False, indent=0))
    print(len(done), "proved,", len(todo), "open")


if __name__ == "__main__":
    main()
