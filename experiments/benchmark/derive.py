"""Let the goal say which intermediate theorems it needs, working backwards.

Repeat with growing effort:
  1. Search for the goal directly, from both of its ends.
  2. If that fails, look at the parts of the terms met on the way back from
     the goal and ask of each: is it equal to something simpler? Keep the
     equalities that hold in every small finite example (models.py).
  3. SUFFICIENCY. Assume those candidates, unproved, and search again. If
     this succeeds, the steps found are a checked proof of
         "axioms + these candidates  =>  goal",
     and the candidates it uses are the intermediate theorems needed.
  4. Each of them becomes a new goal, handled the same way. One that cannot
     be proved is struck off and step 3 is repeated without it.
The goal counts as proved only when every assumption has been proved.
"""
import time
from itertools import product

from common import WEIGHT, leaves, search
from models import Examples
from terms import check_proof, is_var, positions, size, steps, subst, variables


def generalise(l, r):
    """Constants c_a, c_b become variables, named in order of appearance."""
    names = {}

    def f(t):
        if len(t) == 1 and t[0].startswith("c_"):
            return names.setdefault(t[0], f"x{len(names)}")
        return (t[0],) + tuple(map(f, t[1:]))
    return f(l), f(r)


def simplify(t, rules, pool=()):
    """Apply shrinking steps until none is left."""
    while True:
        best = min((v for v, _ in steps(t, rules, [])), key=size, default=t)
        if size(best) >= size(t):
            return t
        t = best


def plain(t, rules):
    """One way of writing a term: a / b unfolded, brackets moved to the
    right where the axioms allow it, shrinking steps applied. Without this
    the "needed" theorems are mostly the goal again in other clothes."""
    names = {r[0] for r in rules}

    def f(t):
        if is_var(t) or len(t) == 1:
            return t
        t = (t[0],) + tuple(map(f, t[1:]))
        if t[0] == "/" and "div" in names:
            t = ("*", t[1], f(("i", t[2])))
        while "assoc" in names and t[0] == "*" and not is_var(t[1]) and t[1][0] == "*":
            t = ("*", t[1][1], f(("*", t[1][2], t[2])))
        return t
    if "div" in names:                       # else a * i(b) would shrink back to a / b
        rules = [r for r in rules if not any(not is_var(u) and u[0] == "/" for e in r[1:] for _, u in positions(e))]
    while True:
        new = simplify(f(t), rules)
        if new == t:
            return t
        t = new


def candidates(p, seen_terms, examples, banned, depth, limit=40):
    rules = p["rules"]
    consts = leaves(p["s"], p["t"], *(x for h in rules for x in h[1:]))
    syms = {(u[0], len(u)) for _, l, r in rules for side in (l, r) for _, u in positions(side) if not is_var(u)}
    ops = sorted(f for f, n in syms if n == 3)
    small = consts + [("i", c) for c in consts if ("i", 2) in syms]
    small += [(o, a, b) for o in ops for a, b in product(list(small), repeat=2)]
    parts = {u for t in seen_terms for _, u in positions(t) if 1 < size(u) <= 9}
    parts = sorted(parts, key=lambda u: (size(u), repr(u)))[:1500]
    order = sorted(set(small), key=lambda u: (size(u), repr(u))) + parts
    # A needed theorem must be simpler than its goal; only for the original
    # goal may a general law be a little longer (size 10 in all).
    length = size(p["s"]) + size(p["t"]) - 1
    room = {"given": length, "free": length if depth else max(length, 10)}
    out = set()
    for space in ("free", "given") if p["hyps"] else ("free",):
        simplest = {}
        for u in order:
            r = simplest.setdefault(examples.values(u, space), u)
            if size(r) < size(u):
                e = plain(u, rules), plain(r, rules)
                if size(e[0]) < size(e[1]):
                    e = e[::-1]
                if e[0] == e[1] or size(e[0]) + size(e[1]) > room[space]:
                    continue
                if space == "free":
                    e = generalise(*e)
                if variables(e[1]) <= variables(e[0]) and e not in banned:
                    out.add(e)
    picked = []
    for l, r in sorted(out, key=lambda e: (size(e[0]) + size(e[1]), repr(e))):
        # Skip what the axioms and simpler candidates give by shrinking alone.
        have = rules + [(f"L{k}", *e) for k, e in enumerate(picked)]
        if len(picked) < limit and plain(l, have) != plain(r, have):
            picked.append((l, r))
    return picked


class Solver:
    def __init__(self, p, budget, seconds):
        self.axioms, self.budget, self.end = p["rules"], budget, time.time() + seconds
        self.made, self.proved, self.failed, self.order = 0, {}, {}, []
        self.conditional = 0                 # times a sufficient set was found

    def out(self):
        return self.made >= self.budget or time.time() > self.end

    def find(self, p, lemmas, effort, seen=None):
        """Search with the given equalities as extra rules."""
        s, t = p["s"], p["t"]
        rules = p["rules"] + [(f"L{k}", *e) for k, e in enumerate(lemmas)]
        proof, n, _ = search(s, t, rules, min(effort, self.budget - self.made), "goal", WEIGHT,
                             seconds=max(0.1, min(8, self.end - time.time())), seen=seen)
        self.made += n
        if proof is None:
            return None, []
        assert check_proof(s, t, proof, rules)
        used = sorted({int(n[1:]) for n, *_ in proof if n[0] == "L"})
        proof = [(lemmas[int(n[1:])] if n[0] == "L" else n, d, path, sub) for n, d, path, sub in proof]
        return proof, [lemmas[k] for k in used]

    def goal(self, p, top, ancestors=(), depth=0):
        """Proof of p["s"] = p["t"], or None; lemmas land in self.proved."""
        effort, examples = 300, None
        s, t = p["s"], p["t"]                # assuming the goal itself is no help
        banned = set(ancestors)
        for a, b in ((s, t), (plain(s, self.axioms), plain(t, self.axioms))):
            banned |= {(a, b), (b, a), generalise(a, b), generalise(b, a)}
        while not self.out() and effort <= top:
            seen = []
            usable = [e for e in self.proved if p["hyps"] or variables(e[0])]
            proof, _ = self.find(p, usable, effort, seen)
            if proof is not None:
                return proof
            if depth < 4:
                examples = examples or Examples(dict(p, rules=[r for r in p["rules"] if r[0][0] != "T"]))
                failed = set()
                for _ in range(3):
                    if self.out():
                        return None
                    cand = candidates(p, seen, examples, banned | failed | set(self.proved)
                                      | {e for e, top in self.failed.items() if top >= effort}, depth)
                    if not cand:
                        break
                    proof, used = self.find(p, usable + cand, effort)
                    if proof is None:
                        break
                    self.conditional += 1
                    bad = [e for e in used if e not in self.proved and not self.lemma(p, e, 4 * effort if depth else self.budget, banned, depth)]
                    if not bad:
                        return proof
                    failed |= set(bad)
            effort *= 4
        return None

    def lemma(self, p, e, top, ancestors, depth):
        const = {v: ("c_" + v,) for v in variables(e[0])}
        if self.failed.get(e, 0) >= top:
            return False
        q = dict(p, s=subst(e[0], const), t=subst(e[1], const), hyps=p["hyps"])
        if const:                            # a general law: the hypotheses play no part
            q.update(hyps=[], rules=[r for r in p["rules"] if r[0][0] != "h"])
        proof = self.goal(q, top, (*ancestors, e, (e[1], e[0])), depth + 1)
        if proof is not None and e not in self.proved:
            self.proved[e] = proof
            self.order.append((e, q["s"], q["t"], proof))
        if proof is None:
            self.failed[e] = top
        return proof is not None


def solve(p, budget=30000, seconds=30.0, top=None):
    """Returns (proof, lemmas used, in order, terms made, seconds)."""
    t0, S = time.time(), Solver(p, budget, seconds)
    proof = S.goal(p, top or budget)
    need = {n for n, *_ in proof or [] if isinstance(n, tuple)}
    kept = []
    for e, s, t, q in reversed(S.order):
        if e in need:
            need |= {n for n, *_ in q if isinstance(n, tuple)}
            kept.append((e, s, t, q))
    kept.reverse()
    if proof is not None:                    # independent replay, in order
        rules = list(p["rules"])
        for e, s, t, q in kept:
            assert check_proof(s, t, q, rules)
            rules.append((e, *e))
        assert check_proof(p["s"], p["t"], proof, rules)
    return proof, kept, S.made, time.time() - t0
