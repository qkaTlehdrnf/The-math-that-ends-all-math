"""Axioms and lemmas as pieces that dock where their shapes fit.

A piece is one side of an equation used as a socket (the part that must
fit) plus the other side (what it becomes). The socket has
  - a rigid skeleton: its function symbols and constants (contact surface)
  - arms: its variables, which grip any subterm
  - tied arms: a variable that appears twice must grip two identical
    subterms, like two hands that must hold the same thing.
A piece docks at a site of a term when the socket's skeleton lies
exactly on the term there (one-way matching). The contact size is the
number of skeleton nodes, i.e. how much surface touches.
"""
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "equational"))
from terms import is_var, match, positions, variables, size  # noqa: E402


def skeleton(t):
    """Number of rigid (non-variable) nodes."""
    return 0 if is_var(t) else 1 + sum(skeleton(a) for a in t[1:])


def arms(t):
    c = Counter()

    def walk(u):
        if is_var(u):
            c[u] += 1
        else:
            for a in u[1:]:
                walk(a)
    walk(t)
    return sum(c.values()), sum(1 for v in c.values() if v > 1)


def pieces(rules):
    """Every rule gives two pieces, one per direction."""
    out = []
    for name, l, r in rules:
        out.append((name, "->", l, r))
        out.append((name, "<-", r, l))
    return out


def describe(piece):
    name, d, sock, res = piece
    n_arms, tied = arms(sock)
    fresh = len(variables(res) - variables(sock))
    return dict(piece=f"{name}{d}", contact=skeleton(sock), arms=n_arms,
                tied=tied, fresh=fresh)


def sites(piece, term):
    """Positions in term where the piece docks."""
    _, _, sock, _ = piece
    return [p for p, sub in positions(term) if match(sock, sub) is not None]


def fusions(p, q):
    """Ways q can dock onto the result of p at a rigid spot: q's socket
    overlaps a non-variable subterm of p's output. This is the geometric
    reading of Knuth-Bendix critical pairs (1970): two pieces fuse where
    their rigid surfaces overlap. Variables are renamed apart."""
    from terms import subst
    _, _, _, out = p
    _, _, sock, _ = q
    ren = {v: v + "'" for v in variables(sock)}
    sock = subst(sock, ren)
    n = 0
    for _, sub in positions(out):
        if not is_var(sub) and unify(sock, sub) is not None:
            n += 1
    return n


def unify(a, b, s=None):
    s = dict(s or {})

    def walk(t):
        while is_var(t) and t in s:
            t = s[t]
        return t

    def occurs(v, t):
        t = walk(t)
        if is_var(t):
            return v == t
        return any(occurs(v, x) for x in t[1:])

    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        x, y = walk(x), walk(y)
        if x == y:
            continue
        if is_var(x):
            if occurs(x, y):
                return None
            s[x] = y
        elif is_var(y):
            stack.append((y, x))
        elif x[0] != y[0] or len(x) != len(y):
            return None
        else:
            stack.extend(zip(x[1:], y[1:]))
    return s
