"""Join formulas to each other, then connect the result to the goal.

Two formulas dock when the left side of one fits, after filling in
variables on both, somewhere inside the left side of the other. The shared
term can then be rewritten in two ways, and "way 1 = way 2" is a new
formula, proved by those two steps. Small new formulas go back into the
pool. Every formula is also used to shorten both sides of the goal, and
now and then the goal is searched backwards with the formulas at hand.

This is the classical completion idea (Knuth and Bendix 1970), which is
also what E and Vampire are built on; nothing here is new except that it
feeds the goal-side search of this project.
"""
import heapq
import time
from collections import Counter

from common import WEIGHT, search
from terms import check_proof, is_var, positions, replace, size, subst


def occurs(v, t, s):
    if is_var(t):
        return t == v or (t in s and occurs(v, s[t], s))
    return any(occurs(v, a, s) for a in t[1:])


def unify(a, b):
    s, stack = {}, [(a, b)]
    while stack:
        a, b = stack.pop()
        while is_var(a) and a in s:
            a = s[a]
        while is_var(b) and b in s:
            b = s[b]
        if a == b:
            continue
        if is_var(a) or is_var(b):
            v, t = (a, b) if is_var(a) else (b, a)
            if occurs(v, t, s):
                return None
            s[v] = t
        elif a[0] != b[0] or len(a) != len(b):
            return None
        else:
            stack += zip(a[1:], b[1:])
    return s


def full(t, s):
    if is_var(t):
        return full(s[t], s) if t in s else t
    return (t[0],) + tuple(full(a, s) for a in t[1:])


def var_count(t):
    return Counter([t]) if is_var(t) else sum((var_count(a) for a in t[1:]), Counter())


def bigger(a, b):
    """Knuth-Bendix order, every symbol of weight 1."""
    if a == b or is_var(a) or var_count(b) - var_count(a):
        return False
    if size(a) != size(b):
        return size(a) > size(b)
    if is_var(b):
        return False
    if (a[0], len(a)) != (b[0], len(b)):
        return (len(a), a[0]) > (len(b), b[0])
    return next(bigger(x, y) for x, y in zip(a[1:], b[1:]) if x != y)


def match(pat, t, s):
    if is_var(pat):
        if pat in s:
            return s[pat] == t
        s[pat] = t
        return True
    return not is_var(t) and pat[0] == t[0] and len(pat) == len(t) and all(match(p, u, s) for p, u in zip(pat[1:], t[1:]))


class Pool:
    def __init__(self, rules):
        self.eqs = {}            # name -> (l, r, proof or None)
        self.active = []         # (name, direction, l, r, always shrinking?)
        self.rules = rules

    def activate(self, name):
        l, r = self.eqs[name][:2]
        if bigger(l, r):
            self.active.append((name, "->", l, r, True))
        elif bigger(r, l):
            self.active.append((name, "<-", r, l, True))
        else:
            self.active += [(name, "->", l, r, False), (name, "<-", r, l, False)]

    def shorten(self, t):
        """Normal form and the steps leading to it."""
        steps, again = [], True
        while again and len(steps) < 200:
            again = False
            for path, u in sorted(positions(t), key=lambda x: -len(x[0])):
                if is_var(u):
                    continue
                for name, d, l, r, down in self.active:
                    s = {}
                    if match(l, u, s):
                        for v in var_count(r):
                            s.setdefault(v, v)
                        new = subst(r, s)
                        if down or bigger(u, new):
                            t, again = replace(t, path, new), True
                            steps.append((name, d, path, s))
                            break
                if again:
                    break
        return t, steps


FLIP = {"->": "<-", "<-": "->"}


def back(steps):
    return [(n, FLIP[d], p, s) for n, d, p, s in reversed(steps)]


def solve(p, seconds=10.0, max_size=40, limit=10**9):
    """Returns (proof, [(name, l, r, proof)] needed, formulas made, seconds)."""
    t0, P, made = time.time(), Pool(p["rules"]), 0
    heap, seen = [], set()

    def push(name, l, r, proof):
        names = {}

        def f(t):
            return names.setdefault(t, f"x{len(names)}") if is_var(t) else (t[0],) + tuple(map(f, t[1:]))
        a, b = f(l), f(r)
        if a == b or (a, b) in seen or (b, a) in seen:
            return
        seen.add((a, b))
        if proof is not None:
            proof = [(n, d, q, {k: rename(v, names) for k, v in s.items()}) for n, d, q, s in proof]
            l, r = a, b
        P.eqs[name] = (l, r, proof)
        heapq.heappush(heap, (size(l) + size(r), len(seen), name))

    def rename(t, names):
        if is_var(t):
            return names.get(t, "x0")
        return (t[0],) + tuple(rename(x, names) for x in t[1:])

    def done(proof):
        need, kept = {n for n, *_ in proof}, []
        for name in reversed([n for n in P.eqs if P.eqs[n][2] is not None]):
            if name in need:
                l, r, q = P.eqs[name]
                need |= {n for n, *_ in q}
                kept.append((name, l, r, q))
        kept.reverse()
        rules = list(p["rules"])
        for name, l, r, q in kept:
            assert check_proof(l, r, q, rules)
            rules.append((name, l, r))
        assert check_proof(p["s"], p["t"], proof, rules)
        return proof, kept, made, time.time() - t0

    for name, l, r in p["rules"]:
        push(name, l, r, None)
    checkpoints = {3, 6, 12, 25, 50, 100, 200, 400}
    processed = 0
    while heap and made < limit and time.time() - t0 < seconds:
        name = heapq.heappop(heap)[2]
        l, r, proof = P.eqs[name]
        if proof is not None:                 # shorten again with what is known now
            a, sa = P.shorten(l)
            b, sb = P.shorten(r)
            if a == b:
                continue
            if sa or sb:
                made += 1
                push(f"J{made}", a, b, back(sa) + [(name, "->", (), {v: v for v in var_count(l) | var_count(r)})] + sb)
                continue
        P.activate(name)
        processed += 1
        s, ss = P.shorten(p["s"])
        t, st = P.shorten(p["t"])
        if s == t:
            return done(ss + back(st))
        if processed in checkpoints or not heap:
            extra = [(n, *P.eqs[n][:2]) for n in dict.fromkeys(a[0] for a in P.active)]
            extra += [(n, *P.eqs[n][:2]) for _, _, n in heapq.nsmallest(10, heap)]
            got, n, _ = search(s, t, extra[:60], 1500, "goal", WEIGHT, seconds=1.5)
            if got is not None:
                return done(ss + got + back(st))
        mine = [x for x in P.active if x[0] == name]
        for one in mine:
            for two in list(P.active):
                for a, b in ((one, two), (two, one)):
                    made = dock(P, a, b, push, made, max_size)
                    if time.time() - t0 > seconds:
                        return None, [], made, time.time() - t0
    left = min(seconds - (time.time() - t0), seconds / 2)
    if not heap and left > 0:                # nothing left to join: one longer look from the goal
        extra = [(n, *P.eqs[n][:2]) for n in dict.fromkeys(a[0] for a in P.active)]
        got, n, _ = search(s, t, extra, 30000, "goal", WEIGHT, seconds=left)
        if got is not None:
            return done(ss + got + back(st))
    return None, [], made, time.time() - t0


def dock(P, one, two, push, made, max_size):
    """Fit the left side of `one` into every place of the left side of `two`."""
    n1, d1, l1, r1, _ = one
    n2, d2, l2, r2, _ = two
    ren = lambda t: "y" + t if is_var(t) else (t[0],) + tuple(map(ren, t[1:]))
    m1, k1 = ren(l1), ren(r1)
    for path, u in positions(l2):
        if is_var(u):
            continue
        s = unify(u, m1)
        if s is None:
            continue
        top, low = full(l2, s), full(r2, s)
        if bigger(low, top):
            continue
        new = full(k1, s)
        if bigger(new, full(u, s)):
            continue
        a = replace(top, path, new)
        if size(a) + size(low) > max_size:
            continue
        s1 = {v: full("y" + v, s) for v in var_count(l1) | var_count(r1)}
        s2 = {v: full(v, s) for v in var_count(l2) | var_count(r2)}
        proof = [(n1, FLIP[d1], path, s1), (n2, d2, (), s2)]
        x, sx = P.shorten(a)
        y, sy = P.shorten(low)
        if x == y:
            continue
        made += 1
        push(f"J{made}", x, y, back(sx) + proof + sy)
    return made
