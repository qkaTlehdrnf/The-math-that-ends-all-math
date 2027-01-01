"""Shapes as vectors, docking as an inner product, joining as a matrix.

Coordinates: one axis per (path, symbol) pair, e.g. ((1, 2), "i") means
"the node reached by child 1 then child 2 is an i". A term is the 0/1
vector of the coordinates it occupies.

  socket vector S   rigid nodes of a piece's socket (variables left out)
  fit               <S, x> = |S|^2  (every rigid node is present)
  contact           <S, x>          (experiment 3's contact size)
  tied arms         P_a x = P_b x   (the subtrees under both arm spots agree)
  joining           x' = R + A x, with A = sum of outer products
                    e_(b+q, f) e_(a+q, f)^T that move each arm's subtree
                    from where the socket holds it (a) to where the
                    output puts it (b); R is the output's rigid part.
Everything here is exact and sparse (dicts), so it can be checked
against the symbolic rewriting of experiment 2 step by step.
"""
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "equational"))
from terms import is_var, positions  # noqa: E402


def sym(t):
    return "var:" + t if is_var(t) else t[0]


def vec(t, at=()):
    """0/1 vector of a term placed at path `at`."""
    return {(at + p, sym(u)): 1 for p, u in positions(t)}


def rigid(sock):
    return {(p, u[0]): 1 for p, u in positions(sock) if not is_var(u)}


def arm_spots(side):
    spots = defaultdict(list)
    for p, u in positions(side):
        if is_var(u):
            spots[u].append(p)
    return spots


def dot(a, b):
    if len(a) > len(b):
        a, b = b, a
    return sum(v * b.get(k, 0) for k, v in a.items())


def project(x, prefix):
    """P_prefix x re-rooted: the subtree under prefix, as its own vector."""
    n = len(prefix)
    return {(p[n:], f): v for (p, f), v in x.items() if p[:n] == prefix}


def shift(S, at):
    return {(at + p, f): v for (p, f), v in S.items()}


class Piece:
    def __init__(self, name, sock, out):
        self.name, self.sock, self.out = name, sock, out
        self.S = rigid(sock)
        self.R = rigid(out)
        self.a = arm_spots(sock)      # var -> socket paths
        self.b = arm_spots(out)       # var -> output paths

    def contact(self, x, at=()):
        return dot(shift(self.S, at), x)

    def fits(self, x, at=()):
        if self.contact(x, at) != len(self.S):
            return False
        for v, spots in self.a.items():
            first = project(x, at + spots[0])
            if not first or any(project(x, at + s) != first for s in spots[1:]):
                return False
        return True

    def join(self, x, at=(), fresh=None):
        """x' = (x without the site) + R + A x, all at path `at`.
        `fresh` gives vectors for output-only variables (new arms)."""
        site = {k: v for k, v in x.items() if k[0][:len(at)] == at}
        rest = {k: v for k, v in x.items() if k not in site}
        new = dict(rest)
        for k, v in shift(self.R, at).items():
            new[k] = v
        for var, outs in self.b.items():
            if var in self.a:
                src = project(x, at + self.a[var][0])       # A: read arm at a
            else:
                src = fresh[var]
            for b in outs:                                   # A: write arm at b
                for (q, f), v in src.items():
                    new[(at + b + q, f)] = v
        return new

    def operator(self, at=(), depth=3, symbols=("*", "i", "e", "var:x", "var:y")):
        """The matrix A written out as outer products (for display).
        Lists (row, col) = (target coordinate, source coordinate)."""
        pairs = []
        for var, outs in self.b.items():
            if var not in self.a:
                continue
            a = self.a[var][0]
            for b in outs:
                for q in _paths(depth):
                    for f in symbols:
                        pairs.append(((at + b + q, f), (at + a + q, f)))
        return pairs


def _paths(depth):
    out, layer = [()], [()]
    for _ in range(depth):
        layer = [p + (i,) for p in layer for i in (1, 2)]
        out += layer
    return out
