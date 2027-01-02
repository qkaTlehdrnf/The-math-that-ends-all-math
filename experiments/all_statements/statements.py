"""Any statement with 'for all' and 'there is' as one exact vector.

1. Tree.   A statement is read into a tree. A bound variable is written as a
           number (how many quantifiers up it was bound), so its name is gone.
2. Witness. Hilbert's trick: name the thing a quantifier talks about after the
           statement itself.  w[P] is "something with P, if there is one".
               there is x with P(x)   is   P(w[P])
               for all x, P(x)        is   P(w[not P])
           So a quantifier can always be taken away (Language.full). In proofs it
           is taken away only where needed: until then the quantified statement
           is one atom, and the two rules open and put connect it to its inside.
3. Vector.  What remains is and/or/not of simple facts ("atoms"). True = 1 and
           false = 0 turn it into a polynomial: not P = 1-P, P and Q = P*Q.
           One axis per product of atoms, one whole number per axis.
The translation looks only at the statement, never at the proof or theorem it
occurs in. So the same statement has the same vector everywhere.
"""
import os, re, sys
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "known_theorems"))
from poly import ONE, P, ZERO, atom, atoms, lift, show, var

TOKEN = re.compile(r"\s*(<->|->|<=|>=|!=|\d+|[A-Za-z_]\w*|[()~&|.,+\-*/=<>])")
QUANT = {"all", "ex"}


# ---------- reading ----------
class Reader:
    """Formula tree: (all|ex, body) (not, a) (and|or|imp|iff, a, b) (rel, name, terms) (le|eq, s, t).
    Term tree: (b, i) bound variable, (P, exact polynomial) closed term, (f, name, terms), (+|-|*, s, t)."""
    def __init__(self, text):
        self.t, self.i = TOKEN.findall(text), 0
        assert "".join(self.t) == re.sub(r"\s", "", text), text

    def peek(self): return self.t[self.i] if self.i < len(self.t) else None
    def take(self, x=None):
        y = self.peek()
        assert x is None or x == y, f"expected {x}, found {y} in {' '.join(self.t)}"
        self.i += 1
        return y

    def formula(self, env=()):
        a = self.implied(env)
        while self.peek() == "<->": self.take(); a = ("iff", a, self.implied(env))
        return a

    def implied(self, env):
        a = self.either(env)
        if self.peek() == "->": self.take(); return ("imp", a, self.implied(env))
        return a

    def either(self, env):
        a = self.both(env)
        while self.peek() == "|": self.take(); a = ("or", a, self.both(env))
        return a

    def both(self, env):
        a = self.unary(env)
        while self.peek() == "&": self.take(); a = ("and", a, self.unary(env))
        return a

    def unary(self, env):
        t = self.peek()
        if t == "~": self.take(); return neg(self.unary(env))
        if t in QUANT:
            self.take()
            names = []
            while self.peek() != ".": names.append(self.take())
            self.take(".")
            body = self.formula((*reversed(names), *env))
            for _ in names: body = (t, body)
            return body
        if t == "(":                                # a bracket around a formula or around a term
            at = self.i
            try:
                self.take(); a = self.formula(env); self.take(")")
                if self.peek() not in ("=", "!=", "<=", "<", ">=", ">", "in", "+", "-", "*", "/"): return a
            except AssertionError: pass
            self.i = at
        s = self.sum(env)
        o = self.peek()
        if o in ("=", "!=", "<=", "<", ">=", ">", "in"):
            self.take()
            r = self.sum(env)
            return {"=": ("eq", s, r), "!=": ("not", ("eq", s, r)), "<=": ("le", s, r), ">=": ("le", r, s),
                    "<": ("not", ("le", r, s)), ">": ("not", ("le", s, r)), "in": ("rel", "in", (s, r))}[o]
        assert s[0] == "f", f"not a statement: {s} in {' '.join(self.t)}"
        return ("rel", s[1], s[2])

    def sum(self, env):
        a = ("-", num(0), self.product(env)) if self.peek() == "-" and self.take() else self.product(env)
        while self.peek() in ("+", "-"): a = (self.take(), a, self.product(env))
        return a

    def product(self, env):
        a = self.single(env)
        while self.peek() in ("*", "/"):
            o, b = self.take(), None
            b = self.single(env)
            a = ("*", a, b) if o == "*" else ("*", a, num(1 / b[1].const()))
        return a

    def single(self, env):
        t = self.take()
        if t == "(": a = self.sum(env); self.take(")"); return a
        if t.isdigit(): return num(int(t))
        if self.peek() == "(":
            self.take()
            args = [self.sum(env)]
            while self.peek() == ",": self.take(); args.append(self.sum(env))
            self.take(")")
            return ("f", t, tuple(args))
        assert re.match(r"[A-Za-z_]", t), f"unexpected {t}"
        return ("b", env.index(t)) if t in env else ("f", t, ())


def num(x): return ("P", lift(x))


def neg(a): return a[1] if a[0] == "not" else ("not", a)


def read(text):
    r = Reader(text)
    a = r.formula()
    assert r.peek() is None, f"left over: {r.t[r.i:]}"
    return close(a)


# ---------- closed terms become exact polynomials, so x + y and y + x are the same ----------
def term(t):
    """The polynomial of a term without free bound variables, or the term with such parts tidied."""
    k = t[0]
    if k in ("P", "b"): return t
    if k == "f":
        a = tuple(map(term, t[2]))
        return ("P", atom(t[1], *(x[1] for x in a)) if a else var(t[1])) if all(x[0] == "P" for x in a) else ("f", t[1], a)
    a, b = term(t[1]), term(t[2])
    if a[0] == b[0] == "P": return ("P", {"+": lambda: a[1] + b[1], "-": lambda: a[1] - b[1], "*": lambda: a[1] * b[1]}[k]())
    return (k, a, b)


def close(a):
    if a[0] in ("le", "eq"): return (a[0], term(a[1]), term(a[2]))
    if a[0] == "rel": return ("rel", a[1], tuple(map(term, a[2])))
    return (a[0], *map(close, a[1:]))


def put(a, t, depth=0):
    """Put the closed term t for the outermost bound variable: plain replacement, nothing can be captured."""
    k = a[0]
    if k == "b": return t if a[1] == depth else a
    if k == "P": return a
    if k in QUANT: return (k, put(a[1], t, depth + 1))
    if k in ("rel", "f"): return (k, a[1], tuple(put(x, t, depth) for x in a[2]))
    return (k, *(put(x, t, depth) for x in a[1:]))


def instance(body, t): return close(put(body, ("P", t)))


WITNESS = {}                                        # name -> (body with holes, number of holes), only for showing


def witness(body):
    """w[body]: closed terms inside the body become arguments, so the name is the bare pattern of the statement."""
    holes = []

    def strip(a):
        if a[0] == "P":
            if a[1].const() is not None: return a
            if a[1] not in holes: holes.append(a[1])
            return ("hole", holes.index(a[1]))
        if a[0] == "b": return a
        if a[0] in ("rel", "f"): return (a[0], a[1], tuple(map(strip, a[2])))
        return (a[0], *map(strip, a[1:]))
    pattern = strip(body)
    name = "w[" + code(pattern) + "]"
    WITNESS[name] = pattern
    return atom(name, *holes) if holes else var(name)


def code(a):
    """Short text that can be read back: the name of a pattern."""
    k = a[0]
    if k == "b": return f"#{a[1]}"
    if k == "hole": return f"@{a[1]}"
    if k == "P": return f"{show(a[1])}"
    if k in ("rel", "f"): return a[1] + ("(" + ",".join(map(code, a[2])) + ")" if a[2] else "")
    return k + "(" + ",".join(map(code, a[1:])) + ")"


# ---------- statement -> and/or/not of atoms ----------
class Some(tuple):
    """The atom 'there is something with this body'. Its axis is named by the VECTOR of the body, so the
    order of and/or, 'not not' and x + y = y + x do not matter inside quantifiers either."""
    def __new__(cls, body, language):
        a = super().__new__(cls, ("ex", body))
        known = language.bodies
        if body not in known:
            v = vector(language.form(close(loose(body))))
            known[body] = frozenset(v.items())
        a.key = known[body]
        a.hash = hash(("ex", a.key))
        return a

    def __eq__(self, o): return self is o or isinstance(o, Some) and self.key == o.key
    def __ne__(self, o): return not self == o
    def __hash__(self): return self.hash
    def __repr__(self): return "ex" + repr(sorted((sorted(map(repr, m)), c) for m, c in self.key))


def loose(a):
    """Bound variables #0, #1, ... taken as plain names, so that terms with them become exact polynomials too."""
    if a[0] == "b": return ("P", var(f"#{a[1]}"))
    if a[0] == "P": return a
    if a[0] in ("rel", "f"): return (a[0], a[1], tuple(map(loose, a[2])))
    return (a[0], *map(loose, a[1:]))


TRUE, FALSE = ("const", True), ("const", False)


class Language:
    """numbers=True: '=' and '<=' are about numbers, and s = t means s <= t and t <= s."""
    def __init__(self, numbers): self.numbers, self.bodies = numbers, {}

    def form(self, a):
        """and/or/not of atoms. A quantified statement inside is kept as one atom ('ex', body); 'for all' is 'not there is not'."""
        k = a[0]
        if k == "ex": return ("atom", Some(a[1], self))
        if k == "all": return ("not", ("atom", Some(neg(a[1]), self)))
        if k == "not":
            b = self.form(a[1])
            return ("const", not b[1]) if b[0] == "const" else neg(b)
        if k in ("and", "or", "imp", "iff"): return (k, self.form(a[1]), self.form(a[2]))
        if k == "rel": return ("atom", ("rel", a[1], tuple(x[1] for x in a[2])))
        s, t = a[1][1], a[2][1]
        if k == "le" or self.numbers:
            one, two = self.le(s - t), self.le(t - s)
            return one if k == "le" else ("and", one, two)
        if s == t: return TRUE
        return ("atom", ("eq", *sorted((s, t), key=show)))

    def le(self, p):
        """p <= 0, scaled so that equal facts look equal."""
        if p.const() is not None: return ("const", p.const() <= 0)
        lead = next(c for m, c in p.key if m)
        return ("atom", ("le", p * (1 / abs(lead))))

    def open(self, e):
        """Quantifier rule 1:  'there is P' -> P(w[P])."""
        return ("imp", ("atom", e), self.form(instance(e[1], witness(e[1]))))

    def put(self, e, t):
        """Quantifier rule 2:  P(t) -> 'there is P'."""
        return ("imp", self.form(instance(e[1], t)), ("atom", e))

    def full(self, a):
        """The same statement with every quantifier replaced by its witness: no quantifier is left."""
        def go(e):
            if e[0] == "const": return e
            if e[0] != "atom": return (e[0], *map(go, e[1:]))
            return go(self.form(instance(e[1][1], witness(e[1][1])))) if e[1][0] == "ex" else e
        return go(self.form(a))


# ---------- vectors over products of atoms ----------
def vector(e):
    """{set of atoms: whole number}: 1 where the statement is true and 0 where it is false; x*x = x."""
    k = e[0]
    if k == "const": return {frozenset(): 1} if e[1] else {}
    if k == "atom": return {frozenset([e[1]]): 1}
    a = vector(e[1])
    if k == "not": return plus({frozenset(): 1}, a, -1)
    b = vector(e[2])
    ab = times(a, b)
    if k == "and": return ab
    if k == "or": return plus(plus(a, b), ab, -1)
    if k == "imp": return plus(plus({frozenset(): 1}, a, -1), ab)
    return plus(plus(plus({frozenset(): 1}, a, -1), b, -1), ab, 2)


def plus(a, b, c=1):
    out = dict(a)
    for m, x in b.items(): out[m] = out.get(m, 0) + c * x
    return {m: x for m, x in out.items() if x}


def times(a, b):
    out = {}
    for m, x in a.items():
        for n, y in b.items(): out[m | n] = out.get(m | n, 0) + x * y
    return {m: x for m, x in out.items() if x}


def leaves(e): return {e[1]} if e[0] == "atom" else set() if e[0] == "const" else set().union(*map(leaves, e[1:]))


def value(e, known):
    """True, False, or None when the known atoms do not decide it."""
    k = e[0]
    if k == "const": return e[1]
    if k == "atom": return known.get(e[1])
    a = value(e[1], known)
    if k == "not": return None if a is None else not a
    b = value(e[2], known)
    if k == "and": return False if a is False or b is False else None if a is None or b is None else True
    if k == "or": return True if a or b else None if a is None or b is None else False
    if k == "imp": return True if a is False or b else None if a is None or b is None else False
    return None if a is None or b is None else a == b
