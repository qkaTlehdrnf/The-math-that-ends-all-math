"""Exact polynomials whose unknowns may be things like sin(x + y).

A polynomial is a vector: one axis per product of atoms, one exact
fraction per axis. An atom is ("v", name) or (function, argument, ...).
"""
from fractions import Fraction


class P:
    __slots__ = ("d", "_key", "_h", "src")

    def __init__(self, d):
        self.d = {m: c for m, c in d.items() if c}
        self._key = self._h = self.src = None      # src: how the statement was written, kept only while TRACE is on

    @property
    def key(self):
        if self._key is None:
            self._key = tuple(sorted(self.d.items(), key=lambda t: (-degree(t[0]), skey(t[0]))))
        return self._key

    def __hash__(self):
        if self._h is None:
            self._h = hash(frozenset(self.d.items()))
        return self._h

    def __eq__(self, o): return self is o or isinstance(o, P) and self.d == o.d
    def __repr__(self): return show(self)

    def __add__(self, o):
        if not isinstance(o, (P, int, Fraction)):
            return NotImplemented
        o, d = lift(o), dict(self.d)
        for m, c in o.d.items():
            d[m] = d.get(m, 0) + c
        return tr("+", self, o, P(d))
    __radd__ = __add__
    def __neg__(self): return tr("-", ZERO, self, P({m: -c for m, c in self.d.items()}))
    def __sub__(self, o):
        if not isinstance(o, (P, int, Fraction)):
            return NotImplemented
        return tr("-", self, lift(o), self + -o)
    def __rsub__(self, o): return lift(o) + -self

    def __mul__(self, o):
        if not isinstance(o, (P, int, Fraction)):
            return NotImplemented
        o, d = lift(o), {}
        for m, c in self.d.items():
            for n, e in o.d.items():
                k = mmul(m, n)
                d[k] = d.get(k, 0) + c * e
        return tr("*", self, o, P(d))
    __rmul__ = __mul__

    def __truediv__(self, o):
        if not isinstance(o, (P, int, Fraction)):
            return NotImplemented
        o = lift(o)
        k = o.const()
        return self * (1 / k) if k else self * atom("inv", o)
    def __rtruediv__(self, o): return lift(o) / self

    def __pow__(self, n):
        n = lift(n)
        k = n.const()
        if k is not None and k.denominator == 1:
            if k < 0:
                return 1 / self ** -int(k)
            out = ONE
            for _ in range(int(k)):
                out = out * self
            return tr("^", self, n, P(out.d))
        return atom("pw", self, n)
    def __rpow__(self, a): return lift(a) ** self

    def const(self):
        """The number this is, or None."""
        return Fraction(0) if not self.d else self.d[()] if set(self.d) == {()} else None


TRACE = [False]


def tr(op, a, b, out):
    """Remember that out was written as  a op b  (same value, unexpanded)."""
    if TRACE[0]:
        out.src = (op, source(a), source(b))
    return out


def source(p): return p.src or ("=", p)


_s = {}


_a = {}


def akey(a):
    if a not in _a:
        _a[a] = a[1] if a[0] == "v" else a[0] + "(" + ",".join(show(x) for x in a[1:]) + ")"
    return _a[a]


def skey(m):
    if m not in _s:
        _s[m] = tuple((akey(a), e) for a, e in m)
    return _s[m]


def degree(m): return sum(e for _, e in m)


_mm = {}


def mmul(m, n):
    if not m: return n
    if not n: return m
    if (m, n) not in _mm:
        d = dict(m)
        for a, e in n:
            d[a] = d.get(a, 0) + e
        _mm[m, n] = tuple(sorted(d.items(), key=lambda t: akey(t[0])))
    return _mm[m, n]


def lift(x):
    return x if isinstance(x, P) else P({(): Fraction(x)})


def atom(f, *args): return P({(((f, *map(lift, args)), 1),): Fraction(1)})
def var(n): return P({((("v", n), 1),): Fraction(1)})
def mono(m, c=1): return P({m: Fraction(c)})
def of_atom(a): return mono(((a, 1),))


ONE, ZERO = lift(1), lift(0)


def show(p):
    if not p.d:
        return "0"
    out = ""
    for m, c in p.key:
        s = "*".join(akey(a) + (f"^{e}" if e > 1 else "") for a, e in m)
        k = "" if abs(c) == 1 and s else str(abs(c)) + ("*" if s else "")
        out += (" - " if c < 0 else " + ") + k + s
    return out[3:] if out[1] == "+" else "-" + out[3:]


def atoms(p):
    return list(dict.fromkeys(a for m in p.d for a, _ in m))


def split_atom(p, a):
    """p as a list of coefficients of powers of atom a."""
    out = {}
    for m, c in p.d.items():
        e = dict(m).get(a, 0)
        out.setdefault(e, {})[tuple(t for t in m if t[0] != a)] = c
    return {e: P(d) for e, d in out.items()}


def replace(p, a, r):
    """(p with a := r, q) where p - new = q * (a - r)."""
    x, new, q = of_atom(a), ZERO, ZERO
    parts = split_atom(p, a)
    if set(parts) <= {0, 1}:
        return parts.get(0, ZERO) + parts[1] * r, parts[1]
    for e, c in parts.items():
        new = new + c * r ** e
        for k in range(e):
            q = q + c * x ** k * r ** (e - 1 - k)
    return new, q
