"""Facts about numbers and about equal things that cannot be true together."""
from fractions import Fraction

from poly import ONE, P, ZERO, atoms, of_atom


def side(atom, sign):
    """A fact as  expression <= 0  or (strict)  expression < 0."""
    return (atom[1], False) if sign else (-atom[1], True)


def adds_up(facts, weights):
    """The certificate: weights >= 0, and the weighted sum of the expressions is a number that cannot be <= 0 (or < 0)."""
    total, strict = ZERO, False
    for (a, s), w in zip(facts, weights):
        if w < 0 or a[0] != "le": return False
        p, st = side(a, s)
        total, strict = total + p * w, strict or st and w > 0
    c = total.const()
    return c is not None and (c > 0 or c == 0 and strict)


def contradiction(true):
    """(facts, weights) among the facts of a model, or None. Products of unknowns count as unknowns."""
    facts = [(a, s) for a, s in true.items() if a[0] == "le"]
    rows = [side(*f) for f in facts]
    axes = {m for p, _ in rows for m in p.d if m}
    # weights w >= 0 and slack s >= 0: every axis sums to 0, numbers sum to s, s + strict weights = 1
    n = len(rows)
    where = {m: i for i, m in enumerate(axes)}
    k = len(axes)
    guess = quick([(where[m] if m else k, j, c) for j, (p, _) in enumerate(rows) for m, c in p.d.items()], [st for _, st in rows], k)
    if guess is None: return None
    for near in (guess, list(range(n))):            # the quick answer only says where to look; the real one is exact
        x = exact([rows[j] for j in near])
        if x is not None:
            used = [(facts[j], w) for j, w in zip(near, x) if w]
            return tuple(f for f, _ in used), tuple(w for _, w in used)
    return None


def quick(entries, strict, k):
    """Which facts probably contradict each other (ordinary rounded arithmetic)."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    n = len(strict)
    entries = entries + [(k, n, -1), (k + 1, n, 1)] + [(k + 1, j, 1) for j, s in enumerate(strict) if s]
    A = coo_matrix(([float(c) for *_, c in entries], ([i for i, *_ in entries], [j for _, j, _ in entries])), (k + 2, n + 1))
    r = linprog(np.ones(n + 1), A_eq=A.tocsr(), b_eq=[0] * (k + 1) + [1], method="highs")
    return [j for j in range(n) if r.x[j] > 1e-9] if r.status == 0 else None


def exact(rows):
    axes = sorted({m for p, _ in rows for m in p.d if m}, key=repr)
    A = [[p.d.get(m, Fraction(0)) for p, _ in rows] + [Fraction(0)] for m in axes]
    A.append([p.d.get((), Fraction(0)) for p, _ in rows] + [Fraction(-1)])
    A.append([Fraction(int(st)) for _, st in rows] + [Fraction(1)])
    x = feasible(A, [Fraction(0)] * (len(axes) + 1) + [Fraction(1)])
    return x and x[:-1]


def feasible(A, b):
    """x >= 0 with A x = b (b >= 0), exact simplex with Bland's rule, or None."""
    m, n = len(A), len(A[0])
    T = [list(A[i]) + [b[i]] for i in range(m)]
    basis = [n + i for i in range(m)]               # artificial variables, kept implicit
    cost = [-sum(T[i][j] for i in range(m)) for j in range(n + 1)]
    while True:
        j = next((j for j in range(n) if cost[j] < 0), None)
        if j is None: break
        best = None
        for i in range(m):
            if T[i][j] > 0:
                r = (T[i][n] / T[i][j], basis[i])
                if best is None or r < best[0]: best = (r, i)
        if best is None: return None
        i = best[1]
        piv = T[i][j]
        T[i] = [v / piv for v in T[i]]
        for k in range(m):
            if k != i and T[k][j]:
                f = T[k][j]
                T[k] = [u - f * v for u, v in zip(T[k], T[i])]
        f = cost[j]
        cost = [u - f * v for u, v in zip(cost, T[i])]
        basis[i] = j
    if cost[n] != 0: return None
    x = [Fraction(0)] * n
    for i, j in enumerate(basis):
        if j < n: x[j] = T[i][n]
    return x


# ---------- equal things ----------
def classes(pairs, things):
    """Union of equals, and f(s) = f(t) when s = t."""
    up = {}
    def find(x):
        while up.get(x, x) != x: x = up[x]
        return x
    todo, seen = list(things), {}
    for p in todo:
        if p in seen: continue
        seen[p] = None
        a = atoms(p)
        if len(a) == 1 and p == of_atom(a[0]) and a[0][0] != "v":
            seen[p] = a[0]
            todo += a[0][1:]
    for s, t in pairs: up[find(s)] = find(t)
    again = True
    while again:
        again, table = False, {}
        for p, a in seen.items():
            if a:
                k = (a[0], *(find(q) for q in a[1:]))
                if k in table and find(table[k]) != find(p): up[find(p)] = find(table[k]); again = True
                table.setdefault(k, p)
    return find


def clash(facts):
    """Do these facts about equal things contradict each other?"""
    eqs = [a[1:] for a, s in facts if a[0] == "eq" and s]
    things = [p for a, _ in facts for p in (a[1:] if a[0] == "eq" else a[2])]
    find = classes(eqs, things)
    if any(a[0] == "eq" and not s and find(a[1]) == find(a[2]) for a, s in facts): return True
    seen = {}
    for a, s in facts:
        if a[0] == "rel":
            k = (a[1], tuple(map(find, a[2])))
            if seen.setdefault(k, s) != s: return True
    return False


def merged(true):
    facts = [(a, s) for a, s in true.items()]
    if not clash(facts): return None
    for f in list(facts):
        rest = [g for g in facts if g != f]
        if clash(rest): facts = rest
    return tuple(facts), ()
