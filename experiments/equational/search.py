"""One-direction vs two-direction (radial from both ends) proof search
for an equation s = t.

one_way : breadth-first from s until it reaches t (a proof written
          left to right, one line after another).
two_way : breadth-first from s and from t at the same time, always
          growing the smaller frontier, until the two meet.
cost    : number of distinct terms generated.
"""
from terms import steps, size, variables


def _pool(s, t, consts):
    vs = sorted(variables(s) | variables(t)) or ["x"]
    return [v for v in vs] + [(c,) for c in consts]


def _expand(frontier, seen, rules, pool, max_size, budget):
    nxt, cost = [], 0
    for u in frontier:
        for v, step in steps(u, rules, pool):
            if size(v) > max_size or v in seen:
                continue
            seen[v] = (u, step)
            nxt.append(v)
            cost += 1
            if cost >= budget:
                return nxt, cost
    return nxt, cost


def _path(seen, end):
    out = []
    while seen[end] is not None:
        prev, step = seen[end]
        out.append(step)
        end = prev
    return out[::-1]


def _invert(step):
    name, d, path, s = step
    return (name, "<-" if d == "->" else "->", path, s)


def one_way(s, t, rules, consts, max_size, budget=200_000):
    pool = _pool(s, t, consts)
    seen = {s: None}
    frontier, cost = [s], 0
    while frontier and cost < budget:
        if t in seen:
            break
        frontier, c = _expand(frontier, seen, rules, pool, max_size, budget - cost)
        cost += c
    if t not in seen:
        return None, cost
    return _path(seen, t), cost


def two_way(s, t, rules, consts, max_size, budget=200_000):
    pool = _pool(s, t, consts)
    A, B = {s: None}, {t: None}
    fa, fb, cost = [s], [t], 0
    meet = s if s == t else None
    while meet is None and (fa or fb) and cost < budget:
        grow_a = fa and (not fb or len(fa) <= len(fb))
        if grow_a:
            fa, c = _expand(fa, A, rules, pool, max_size, budget - cost)
            hits = [u for u in fa if u in B]
        else:
            fb, c = _expand(fb, B, rules, pool, max_size, budget - cost)
            hits = [u for u in fb if u in A]
        cost += c
        if hits:
            meet = hits[0]
    if meet is None:
        return None, cost
    # The t side was grown from t towards `meet`. Walking back from meet,
    # each stored step rewrote prev into u; its inverse rewrites u into
    # prev, which is exactly the next line of a proof from meet to t.
    tail, u = [], meet
    while B[u] is not None:
        prev, step = B[u]
        tail.append(_invert(step))
        u = prev
    return _path(A, meet) + tail, cost
