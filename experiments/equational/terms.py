"""Terms, substitution, matching and one-step rewriting.

A variable is a str ("x"). An application is a tuple (f, arg1, ...),
a constant is (c,). Equations are pairs (lhs, rhs) and hold for every
substitution of their variables. One proof step replaces an instance of
one side of an axiom, at any position, by the same instance of the other
side. This is equational logic: the simplest real proof system with
variables and substitution.
"""


def is_var(t):
    return isinstance(t, str)


def subst(t, s):
    if is_var(t):
        return s.get(t, t)
    return (t[0],) + tuple(subst(a, s) for a in t[1:])


def match(pat, t, s=None):
    """One-way matching: find s with subst(pat, s) == t, or None."""
    s = dict(s or {})
    stack = [(pat, t)]
    while stack:
        p, u = stack.pop()
        if is_var(p):
            if p in s:
                if s[p] != u:
                    return None
            else:
                s[p] = u
        elif is_var(u) or p[0] != u[0] or len(p) != len(u):
            return None
        else:
            stack.extend(zip(p[1:], u[1:]))
    return s


def variables(t, acc=None):
    acc = set() if acc is None else acc
    if is_var(t):
        acc.add(t)
    else:
        for a in t[1:]:
            variables(a, acc)
    return acc


def size(t):
    return 1 if is_var(t) else 1 + sum(size(a) for a in t[1:])


def positions(t, path=()):
    yield path, t
    if not is_var(t):
        for i, a in enumerate(t[1:], 1):
            yield from positions(a, path + (i,))


def replace(t, path, new):
    if not path:
        return new
    i = path[0]
    return t[:i] + (replace(t[i], path[1:], new),) + t[i + 1:]


def show(t):
    if is_var(t):
        return t
    if len(t) == 1:
        return t[0]
    if t[0] in ("*", "+") and len(t) == 3:
        return f"({show(t[1])} {t[0]} {show(t[2])})"
    return f"{t[0]}({', '.join(show(a) for a in t[1:])})"


def _fill_pool(extra_vars, pool):
    """Ways to instantiate variables that appear only on the new side
    of a step (e.g. using e = i(y) * y right to left picks y)."""
    if not extra_vars:
        yield {}
        return
    v, rest = extra_vars[0], extra_vars[1:]
    for p in pool:
        for s in _fill_pool(rest, pool):
            s = dict(s)
            s[v] = p
            yield s


def steps(t, rules, pool, max_fill=3):
    """All terms reachable from t in one step.
    rules: list of (name, lhs, rhs), each usable in both directions.
    Fresh variables are filled from `pool` plus the small subterms of t.
    Yields (new_term, (rule name, direction, path, substitution))."""
    local = list(pool)
    for _, u in positions(t):
        if size(u) <= max_fill and u not in local:
            local.append(u)
    pool = local
    for path, sub in positions(t):
        for name, l, r in rules:
            for d, a, b in (("->", l, r), ("<-", r, l)):
                s = match(a, sub)
                if s is None:
                    continue
                extra = sorted(variables(b) - set(s))
                for s2 in _fill_pool(extra, pool):
                    s3 = {**s, **s2}
                    yield replace(t, path, subst(b, s3)), (name, d, path, s3)


def check_proof(start, goal, proof, rules):
    """Replay a proof independently and confirm it ends at `goal`."""
    table = {n: (l, r) for n, l, r in rules}
    t = start
    for name, d, path, s in proof:
        l, r = table[name]
        a, b = (l, r) if d == "->" else (r, l)
        sub = dict(positions(t))[path]
        if subst(a, s) != sub:
            return False
        t = replace(t, path, subst(b, s))
    return t == goal
