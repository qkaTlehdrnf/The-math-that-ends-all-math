"""Prove  left = right  by adding up multiples of basic formulas.

Every basic formula used is an instance "atom = something" or a given
condition "this is 0", and the result is a list of pairs
    (multiplier, instance)   with   left - right = sum of multiplier * (its left - its right)
so a proof is literally a sum of vectors that lands on the goal.

How the instances are found, always starting from the goal:
 1. open up each function in the goal with the formula that fits it
    (sin(x + y), log(a b), D(f g), ...), until nothing fits;
 2. multiply by denominators;
 3. look for multiples of the remaining relations (sin^2 + cos^2 = 1, the
    conditions of the theorem) that cancel what is left: linear algebra.
"""
from fractions import Fraction
from math import gcd

from poly import ONE, P, ZERO, akey, atom, atoms, degree, lift, mmul, mono, of_atom, replace, split_atom, var

FUNCTIONS = set("fghuvwFGPQRTU")              # letters that may depend on x (or x, y, z)
COORD = {"D": "x", "Dx": "x", "Dy": "y", "Dz": "z", "Dt": "t"}
AT = {"at0": ("x", "a"), "at1": ("x", "b"), "X0": ("x", "a"), "X1": ("x", "b"), "Y0": ("y", "c"), "Y1": ("y", "d"), "Z0": ("z", "e"), "Z1": ("z", "k")}
ORDER = ["Dx", "Dy", "Dz", "Dt", "D"]
INT = {"Int": ("D", "at0", "at1", "x"), "Ix": ("Dx", "X0", "X1", "x"), "Iy": ("Dy", "Y0", "Y1", "y"), "Iz": ("Dz", "Z0", "Z1", "z")}


class Fail(Exception):
    pass


class Inst:
    """left = right, by axiom `name` at `args`, or by rewriting inside an argument."""
    def __init__(self, left, right, name, args=(), side=(), sub=None):
        self.left, self.right, self.name, self.args, self.side, self.sub = left, right, name, args, side, sub


def terms(p): return [mono(m, c) for m, c in p.key]


class Prover:
    def __init__(self, hyps=(), recur=None, functions=FUNCTIONS, ne=(), nat=False, rewrite=(), fields=()):
        self.ne, self.given = list(ne), list(hyps)
        self.hyps, self.recur, self.functions = list(hyps), recur or {}, functions
        self.hints = {}
        self.units, self.memo, self.nat, self.fields = {}, {}, nat, fields
        # conditions of the form  atom = something  are used like formulas, even inside integrals
        self.eqs = {a: Inst(of_atom(a), r, "given", (n,)) for n, a, r in rewrite}

    # ---------- what depends on what ----------
    def depends(self, p, x):
        """May p change with the coordinate x?"""
        for a in atoms(p):
            if a[0] == "v":
                if a[1] == x or a[1] in self.functions or a[1][0] in "FGH" and a[1][1:].isdigit():
                    return True
            elif a[0] in AT:
                if AT[a[0]][0] != x and self.depends(a[1], x):
                    return True
            elif a[0] in INT:
                if INT[a[0]][3] != x and self.depends(a[1], x):
                    return True
            elif any(self.depends(q, x) for q in a[1:]):
                return True
        return False

    # ---------- common measure of x, x/2, 3x ... inside sin, exp ----------
    def scan(self, p):
        for a in atoms(p):
            if a[0] in ("sin", "cos", "exp", "pw"):
                for m, c in a[-1].d.items():
                    k = (a[0] if a[0] in ("exp", "pw") else "trig", m)
                    u = self.units.get(k, Fraction(0))
                    self.units[k] = Fraction(gcd(u.numerator * c.denominator, c.numerator * u.denominator), u.denominator * c.denominator)
            for q in a[1:] if a[0] != "v" else ():
                self.scan(q)

    # ---------- step 1: formulas that fit an atom ----------
    def rule(self, a):
        if a not in self.memo:
            self.memo[a] = self.eqs.get(a) or self._args(a) or self._rule(a)
        return self.memo[a]

    def _args(self, a):
        """First tidy the inside: f(p) = f(p') once p = p' is proved."""
        if a[0] == "v" or a[0] in ("Int", "Ix", "Iy"):
            return None
        for i, p in enumerate(a[1:], 1):
            q, steps = self.normal(p)
            if q != p:
                return Inst(of_atom(a), atom(a[0], *a[1:i], q, *a[i + 1:]), "inside", (i,), (), (p, q, [], steps))
        return None

    def _rule(self, a):
        f, x = a[0], of_atom(a)
        if f == "v":
            return None
        p = a[1]
        ts = terms(p)
        one = lambda r, name, *args, side=(): Inst(x, r, name, args, side)
        if f in ("sin", "cos"):
            s, c = (lambda t: atom("sin", t)), (lambda t: atom("cos", t))
            pi = var("pi")
            k = p.d.get(((("v", "pi"), 1),), 0)
            if not p.d:
                return one(lift(f == "cos"), f + "_zero")
            if k >= Fraction(1, 2):
                r = p - pi / 2
                return one(c(r) if f == "sin" else -s(r), f + "_add_half_pi", r)
            if k < 0:
                r = p + pi / 2
                return one(-c(r) if f == "sin" else s(r), f + "_sub_half_pi", r)
            if p == pi * k and k in (Fraction(1, 6), Fraction(1, 4), Fraction(1, 3)):
                h3, h2 = atom("sqrt", 3) / 2, atom("sqrt", 2) / 2
                val = {6: (lift(Fraction(1, 2)), h3), 4: (h2, h2), 3: (h3, lift(Fraction(1, 2)))}[k.denominator][f == "cos"]
                return one(val, f"{f}_pi_{k.denominator}")
            if p == pi * k and k in (Fraction(1, 12), Fraction(5, 12)):
                q, r = pi / 4, pi * (k - Fraction(1, 4))
                return one(s(q) * c(r) + c(q) * s(r) if f == "sin" else c(q) * c(r) - s(q) * s(r), f + "_add", q, r)
            if len(ts) == 1:
                (m, c0), = p.d.items()
                if c0 < 0:
                    return one(-s(-p) if f == "sin" else c(-p), f + "_neg", -p)
                u = self.units.get(("trig", m), c0)
                if c0 <= u:
                    return None
                q, r = mono(m, c0 - u), mono(m, u)
            else:
                q, r = ts[0], p - ts[0]
            return one(s(q) * c(r) + c(q) * s(r) if f == "sin" else c(q) * c(r) - s(q) * s(r), f + "_add", q, r)
        if f == "exp":
            e = lambda t: atom("exp", t)
            if not p.d:
                return one(ONE, "exp_zero")
            if len(ts) == 1:
                (m, c0), = p.d.items()
                if c0 < 0:
                    return one(atom("inv", e(-p)), "exp_neg", -p)
                if c0 == 1 and len(m) == 1 and m[0][1] == 1 and m[0][0][0] == "log":
                    return one(m[0][0][1], "exp_log", m[0][0][1], side=(("Pos", m[0][0][1]),))
                u = self.units.get(("exp", m), c0)
                if any(t[0][0] == "log" for t in m) and c0.denominator == 1:
                    u = Fraction(1)
                if c0 <= u:
                    return None
                return one(e(mono(m, c0 - u)) * e(mono(m, u)), "exp_add", mono(m, c0 - u), mono(m, u))
            return one(e(ts[0]) * e(p - ts[0]), "exp_add", ts[0], p - ts[0])
        if f in ("log", "sqrt"):
            return self._root(a, f, p, ts, one)
        if f == "inv":
            return self._inv(p, one)
        if f == "pw":
            return self._pw(p, a[2], one)
        if f in COORD:
            return self._diff(f, p, ts, one)
        if f in AT:
            return self._at(f, p, ts, one)
        if f in INT:
            return self._int(a, f, p, ts, one)
        if f in self.recur:
            return self.recur[f](p, one)
        return None

    def _root(self, a, f, p, ts, one):
        g = lambda t: atom(f, t)
        if len(ts) != 1:
            return None
        (m, c), = p.d.items()
        if p == ONE:
            return one(lift(f == "sqrt"), f + "_one")
        if f == "sqrt" and not p.d:
            return one(ZERO, "sqrt_zero")
        if c < 0:
            return None
        if c != 1 and m:
            return one(g(lift(c)) + g(mono(m)) if f == "log" else g(lift(c)) * g(mono(m)), f + "_mul", lift(c), mono(m),
                       side=(("Pos", lift(c)), ("Pos", mono(m))))
        if not m:                                   # a number
            n, d = c.numerator, c.denominator
            if d > 1:
                x, y = lift(n), lift(d)
                if f == "log":
                    return one(g(x) - g(y), "log_div", x, y, side=(("Pos", x), ("Pos", y)))
                return one(g(x) / g(y), "sqrt_div", x, y, side=(("Pos", x), ("Pos", y)))
            q = next((q for q in range(2, n) if n % q == 0), None)
            if f == "sqrt":
                r = next((r for r in range(n, 1, -1) if n % (r * r) == 0), None)
                if r and r * r == n:
                    return one(lift(r), "sqrt_sq", lift(r), side=(("Pos", lift(r)),))
                q = r * r if r else q
            if not q:
                return None
            x, y = lift(q), lift(n // q)
        else:
            (b, e), rest = m[0], m[1:]
            if b[0] == "inv" and e == 1 and not rest:
                return one(-g(b[1]) if f == "log" else 1 / g(b[1]), f + "_inv", b[1], side=(("Pos", b[1]),))
            if f == "sqrt" and e == 2 and not rest:
                return one(of_atom(b), "sqrt_sq", of_atom(b), side=(("Pos", of_atom(b)),))
            if f == "log" and e == 1 and not rest and b[0] == "exp":
                return one(b[1], "log_exp", b[1])
            if f == "log" and e == 1 and not rest and b[0] == "pw":
                return one(b[2] * g(b[1]), "log_pw", b[1], b[2], side=(("Pos", b[1]),))
            if f == "log" and e == 1 and not rest and b[0] == "sqrt":
                return one(g(b[1]) / 2, "log_sqrt", b[1], side=(("Pos", b[1]),))
            if e == 1 and not rest:
                return None
            k = 2 if f == "sqrt" and e > 2 else e if f == "sqrt" and rest else 1
            x = mono(((b, k),))
            y = mono(tuple(t for t in ((b, e - k), *rest) if t[1]))
        return one(g(x) + g(y) if f == "log" else g(x) * g(y), f + "_mul", x, y, side=(("Pos", x), ("Pos", y)))

    def _inv(self, p, one):
        i = lambda t: atom("inv", t)
        if p.const():
            return one(lift(1 / p.const()), "inv_num", p)
        if len(p.d) == 1:
            (m, c), = p.d.items()
            (b, e), rest = m[0], m[1:]
            if c != 1:
                return one(i(mono(m)) * (1 / c), "inv_scale", lift(c), mono(m))
            if b[0] == "inv" and e == 1 and not rest:
                return one(b[1], "inv_inv", b[1], side=(("Ne", b[1]),))
            if e == 1 and not rest:
                return None
            x, y = of_atom(b), mono(tuple(t for t in ((b, e - 1), *rest) if t[1]))
            return one(i(x) * i(y), "inv_mul", x, y)
        # a fraction inside: 1/(1/a + 1/b) = ab/(b + a)
        bad = [b for b in atoms(p) if b[0] == "inv"]
        if bad:
            d, q = bad[0][1], p
            k = max(split_atom(p, bad[0]))
            q = ZERO
            for e, c in split_atom(p, bad[0]).items():
                q = q + c * d ** (k - e)
            return one(d ** k * i(q), "inv_clear", p, d ** k, q, side=(("Ne", d),))
        lead = p.key[0][1]
        if lead != 1:
            return one(i(p * (1 / lead)) * (1 / lead), "inv_scale", lift(lead), p * (1 / lead))
        common = None                              # inv(ab + ac) = inv(a) inv(b + c)
        for m in p.d:
            s = dict(m)
            common = s if common is None else {b: min(e, s.get(b, 0)) for b, e in common.items()}
        common = tuple(sorted(((b, e) for b, e in common.items() if e), key=lambda t: akey(t[0])))
        if common:
            x = mono(common)
            y = P({tuple((b, e - dict(common).get(b, 0)) for b, e in m if e > dict(common).get(b, 0)): c for m, c in p.d.items()})
            return one(i(x) * i(y), "inv_mul", x, y)
        return None

    def _pw(self, p, n, one):
        w = lambda a, e: atom("pw", a, e)
        inner = one
        def one(r, name, *args):                    # base > 0, or whole-number exponent
            bases, exps = (args[:-1], args[-1:]) if name == "mul_pw" else (args[:1], args[1:])
            side = () if name in ("one_pw", "pw_zero") else tuple(("Nat", e) for e in exps) if self.nat else tuple(("Pos", b) for b in bases)
            return inner(r, name, *args, side=side + ((("Ne", args[0]),) if name in ("pw_pred", "pw_neg", "inv_pw") else ()))
        if p == ONE:
            return one(ONE, "one_pw", n)
        if not n.d:
            return one(ONE, "pw_zero", p)
        ts = terms(n)
        if len(ts) > 1:
            k = n.d.get((), None)
            if k is not None:
                r = n - k
                if k < 0:
                    return one(w(p, n + 1) / p, "pw_pred", p, n)
                return one(w(p, n - 1) * p, "pw_succ", p, n - 1)
            return one(w(p, ts[0]) * w(p, n - ts[0]), "pw_add", p, ts[0], n - ts[0])
        (m, c), = n.d.items()
        if not m:
            return one(w(p, n - 1) * p, "pw_succ", p, n - 1) if c > 0 and c.denominator == 1 else None
        if c < 0:
            return one(1 / w(p, -n), "pw_neg", p, -n)
        u = self.units.get(("pw", m), c)
        if c > u:
            return one(w(p, mono(m, c - u)) * w(p, mono(m, u)), "pw_add", p, mono(m, c - u), mono(m, u))
        if len(p.d) == 1:
            (q, k), = p.d.items()
            if not q and k.denominator == 1 and k > 1:
                j = next((j for j in range(2, int(k)) if k % j == 0), None)
                if j:
                    return one(w(lift(j), n) * w(lift(k / j), n), "mul_pw", lift(j), lift(k / j), n)
            if q and k != 1:
                return one(w(lift(k), n) * w(mono(q), n), "mul_pw", lift(k), mono(q), n)
            if q:
                (b, e), rest = q[0], q[1:]
                if b[0] == "inv" and e == 1 and not rest:
                    return one(1 / w(b[1], n), "inv_pw", b[1], n)
                if b[0] == "pw" and e == 1 and not rest:
                    return one(w(b[1], b[2] * n), "pw_pw", b[1], b[2], n)
                if e > 1 or rest:
                    x, y = of_atom(b), mono(tuple(t for t in ((b, e - 1), *rest) if t[1]))
                    return one(w(x, n) * w(y, n), "mul_pw", x, y, n)
        return None

    def _diff(self, f, p, ts, one):
        d, x = (lambda t: atom(f, t)), COORD[f]
        if not self.depends(p, x):
            return one(ZERO, f + "_const", p, side=(("Const" + f[1:], p),))
        if len(ts) > 1:
            return one(d(ts[0]) + d(p - ts[0]), f + "_add", ts[0], p - ts[0])
        (m, c), = p.d.items()
        if c != 1:
            return one(c * d(mono(m)), f + "_scale", lift(c), mono(m), side=(("Const" + f[1:], lift(c)),))
        (b, e), rest = m[0], m[1:]
        if e > 1 or rest:
            u, v = of_atom(b), mono(tuple(t for t in ((b, e - 1), *rest) if t[1]))
            return one(d(u) * v + u * d(v), f + "_mul", u, v)
        if b == ("v", x):
            return one(ONE, f + "_x")
        if b[0] == "v":
            return None
        u = b[1]
        if b[0] in COORD:                           # mixed partial derivatives: fixed order
            return one(atom(b[0], d(u)), f"{f}_{b[0]}", u) if ORDER.index(b[0]) < ORDER.index(f) else None
        if b[0] in INT and INT[b[0]][3] != x:
            return one(atom(b[0], d(u)), f"{f}_{b[0]}", u)
        if b[0] in ("sin", "cos", "exp"):
            r = {"sin": atom("cos", u), "cos": -atom("sin", u), "exp": of_atom(b)}[b[0]]
            return one(r * d(u), f"{f}_{b[0]}", u)
        if b[0] == "inv":
            return one(-d(u) * atom("inv", u) ** 2, f + "_inv", u, side=(("Ne", u),))
        if b[0] == "log":
            return one(d(u) / u, f + "_log", u, side=(("Pos", u),))
        if b[0] == "sqrt":
            return one(d(u) * atom("inv", atom("sqrt", u)) * Fraction(1, 2), f + "_sqrt", u, side=(("Pos", u),))
        if b[0] == "pw" and not self.depends(b[2], x):
            return one(b[2] * of_atom(b) / u * d(u), f + "_pw", u, b[2], side=(("Pos", u), ("Const" + f[1:], b[2])))
        return None

    def _at(self, f, p, ts, one):
        g, (x, end) = (lambda t: atom(f, t)), AT[f]
        if not self.depends(p, x):
            return one(p, f + "_const", p, side=(("Const" + ("" if f[:2] == "at" else x), p),))
        if len(ts) > 1:
            return one(g(ts[0]) + g(p - ts[0]), f + "_add", ts[0], p - ts[0])
        (m, c), = p.d.items()
        u, v = (lift(c), mono(m)) if c != 1 else (of_atom(m[0][0]), mono(tuple(t for t in ((m[0][0], m[0][1] - 1), *m[1:]) if t[1])))
        if v != ONE:
            return one(g(u) * g(v), f + "_mul", u, v)
        b = m[0][0]
        if b == ("v", x):
            return one(var(end), f + "_x")
        if b[0] in ("sin", "cos", "exp", "log", "sqrt", "inv"):
            side = {"log": (("Pos", b[1]),), "sqrt": (("Pos", b[1]),), "inv": (("Ne", b[1]),)}.get(b[0], ())
            return one(atom(b[0], g(b[1])), f"{f}_{b[0]}", b[1], side=side)
        if b[0] == "pw":
            return one(atom("pw", g(b[1]), g(b[2])), f + "_pw", b[1], b[2], side=(("Pos", b[1]),))
        if b[0] in COORD and COORD[b[0]] != x and (f + b[0][1:]) not in ("",):
            return one(atom(b[0], g(b[1])), f"{f}_{b[0]}", b[1])
        if b[0] in INT and INT[b[0]][3] != x:
            return one(atom(b[0], g(b[1])), f"{f}_{b[0]}", b[1])
        if b[0] in AT and AT[b[0]][0] != x and b[0] < f:
            return one(atom(b[0], g(b[1])), f"{f}_{b[0]}", b[1])
        return None

    def _int(self, a, f, p, ts, one):
        d, lo, hi, x = INT[f]
        g, tail = (lambda t: atom(f, t)), "" if f == "Int" else x
        q, steps = self.normal(p)
        if q != p:
            return Inst(of_atom(a), g(q), "inside", (1,), (), (p, q, [], steps))
        if len(ts) > 1:
            return one(g(ts[0]) + g(p - ts[0]), f + "_add", ts[0], p - ts[0])
        if not p.d:
            return one(ZERO, f + "_zero")
        (m, c), = p.d.items()
        out = mono(tuple(t for t in m if not self.depends(of_atom(t[0]), x)), c)
        if out != ONE:
            r = mono(tuple(t for t in m if self.depends(of_atom(t[0]), x)))
            return one(out * g(r), f + "_scale", out, r, side=(("Const" + tail, out),))
        # a derivative in the other direction: change the order of integration
        if len(m) == 1 and m[0][1] == 1 and m[0][0][0] == "Iy" and f == "Ix":
            inner = m[0][0][1]
            if len(inner.d) == 1 and [b[0] for b in atoms(inner)] == ["Dx"]:
                return one(atom("Iy", atom("Ix", inner)), "fubini", inner)
        if len(m) == 1 and m[0][1] == 1 and m[0][0][0] == "Ix" and f == "Iy":
            inner = m[0][0][1]
            if len(inner.d) == 1 and [b[0] for b in atoms(inner)] == ["Dy"]:
                return one(atom("Ix", atom("Iy", inner)), "fubini'", inner)
        if f != "Int" and not (len(m) == 1 and m[0][1] == 1 and m[0][0][0] == d) and self.unknown(p):
            return None                             # left to by_parts
        found = self._antiderivative(d, x, p)
        if found is None:
            return None
        F, proof = found
        # Int p = Int (D F) = F(b) - F(a)
        return Inst(of_atom(a), atom(hi, F) - atom(lo, F), f + "_ftc", (F,), (), (atom(d, F), p, *proof))

    def unknown(self, p):
        """Does p contain functions we know nothing about?"""
        return any(self.unknown(q) for a in atoms(p) if a[0] != "v" for q in a[1:]) or any(
            a[0] == "v" and a[1] not in COORD.values() and self.depends(of_atom(a), "x") for a in atoms(p))

    def equal(self, left, right):
        """A complete proof of left = right (no conditions needed), or None."""
        try:
            q, steps = self.normal(left - right)
            return self.finish(q, steps)
        except Fail:
            return None

    def _antiderivative(self, d, x, p):
        """Guess pieces whose derivative could contain p, then solve for
        the coefficients. Any guess is fine: the derivative is checked."""
        for F in self.hints.get(x, ()):
            proof = self.equal(atom(d, F), p)
            if proof is not None:
                return F, proof
        todo, pieces, X = [p], [], var(x)
        swap = {"sin": "cos", "cos": "sin"}
        for _ in range(3):
            new = []
            for q in todo:
                for m in q.d:
                    opts = [mono(m) * X]
                    for a, e in m:
                        rest = mono(tuple(t for t in ((a, e - 1), *(t for t in m if t[0] != a)) if t[1]))
                        if a[0] in swap:
                            opts += [rest * atom(swap[a[0]], a[1]), mono(m) * atom(swap[a[0]], a[1])]
                        if a[0] in ("exp", "sin", "cos") or a[0] == "pw":
                            opts.append(mono(m))
                        if a == ("v", x):
                            opts.append(rest)
                        if a[0] == d:
                            opts += [rest * a[1], rest * a[1] * a[1]]
                        if a[0] == "inv":
                            opts.append(atom("log", a[1]))
                            for k, _ in m:
                                if k[0] in swap:
                                    opts += [atom("inv", of_atom(k)), atom(swap[k[0]], k[1]) * of_atom(a)]
                            k = atoms(a[1])[0]
                            if k[0] in swap:
                                opts.append(atom(swap[k[0]], k[1]) * of_atom(a))
                        if a[0] == "log":
                            opts += [mono(m) * X, rest * X, mono(m) * of_atom(a)]
                        if a[0] == "inv":
                            opts += [rest * atom("log", a[1]), mono(m), rest * of_atom(a)]
                        if a[0] == "sqrt":
                            opts += [mono(m) * X, mono(m) * a[1]]
                    opts += [o * atom("inv", k) for o in list(opts) for k in self._speeds(d, m)]
                    for o in opts:
                        if o not in pieces and o != ONE and len(pieces) < 60:
                            pieces.append(o)
            images = []
            for o in pieces:
                try:
                    images.append(self.settle(self.normal(atom(d, o))[0]))
                except Fail:
                    images.append(None)
            for loose in (False, True):
                sol = solve_linear(self.settle(p), images, self.slack(p, images) if loose else ())
                if sol is not None:
                    F = sum((pieces[i] * c for i, c in sol.items()), ZERO)
                    proof = self.equal(atom(d, F), p)
                    if proof is not None:
                        return F, proof
            todo = [v for v in images if v is not None and v.d and len(v.d) < 6][:8]
        return None

    def slack(self, p, images):
        """Multiples of sin^2 + cos^2 = 1, k * 1/k = 1, ... that could matter here."""
        rel = [r.left - r.right for r in self.relations(sum((v for v in images if v is not None), p), hyps=False)]
        out, done, todo = [], set(), {m for v in [p, *images] if v is not None for m in v.d}
        for _ in range(2):
            new = set()
            for m in todo:
                for i, q in enumerate(rel):
                    for n in q.d:
                        k = mdiv(m, n)
                        if k is not None and (i, k) not in done and len(out) < 1500:
                            done.add((i, k))
                            out.append(mono(k) * q)
                            new |= set(out[-1].d)
            todo = new - todo
        return out

    def _speeds(self, d, m):
        out = []
        for a, _ in m:
            if a[0] in ("sin", "cos", "exp"):
                s = self.normal(atom(d, a[1]))[0]
                if a[0] in ("sin", "cos", "exp") and s.const() is None and len(s.d) == 1 and not self.depends(s, COORD[d]):
                    out.append(s)
        return out + [s * s for s in out] + [a[2] + 1 for a, _ in m if a[0] == "pw"]

    def settle(self, p):
        """Normal form for comparing: k * (1/k) = 1, sin^2 = 1 - cos^2."""
        return self.normal(self._simple(p))[0]

    def _simple(self, p):
        again = True
        while again:
            again = False
            for m, c in p.key:
                e = dict(m)
                for a in e:
                    if a[0] == "inv" and len(a[1].d) == 1:
                        (k, _), = a[1].d.items()
                        if len(k) == 1 and e.get(k[0][0], 0):
                            n = {**e, a: e[a] - 1, k[0][0]: e[k[0][0]] - 1}
                            p = p - mono(m, c) + mono(tuple(sorted(((b, x) for b, x in n.items() if x), key=lambda t: akey(t[0]))), c)
                            again = True
                            break
                if again:
                    break
        return p

    def normal(self, p):
        """(p', steps): p - p' = sum of multiplier * (left - right)."""
        steps, guard = [], 0
        while True:
            for a in atoms(p):
                r = self.rule(a)
                if r is not None:
                    p, q = replace(p, a, r.right)
                    if q.d:
                        steps.append((q, r))
                    break
            else:
                return p, steps
            guard += 1
            if guard > 5000 or len(p.d) > 4000:
                raise Fail("too long")

    # ---------- steps 2 and 3 ----------
    def relations(self, g, hyps=True):
        out = []
        for a in {b for q in [g, *(h for h, _ in self.hyps if hyps)] for b in atoms(q)}:
            if a[0] in ("sin", "cos"):
                s, c = atom("sin", a[1]), atom("cos", a[1])
                out.append(Inst(s ** 2 + c ** 2, ONE, "sin_sq_add_cos_sq", (a[1],)))
            if a[0] == "sqrt":
                out.append(Inst(of_atom(a) ** 2, a[1], "sq_sqrt", (a[1],), (("Pos", a[1]),)))
            if a[0] == "inv":
                out.append(Inst(a[1] * of_atom(a), ONE, "mul_inv", (a[1],), (("Ne", a[1]),)))
        seen, res = set(), []
        for r in out:
            k = (r.name, r.args)
            if k not in seen:
                seen.add(k)
                res.append(r)
        return sorted(res, key=lambda r: (r.name, repr(r.args)))

    def by_parts(self, g):
        """Int of D(F) is known at the ends: one relation for every guess of F."""
        out, seen, todo = [], set(), [g]
        for _ in range(3):
            new = []
            for q in todo:
                for a in atoms(q):
                    chain, p = [], of_atom(a)
                    while len(p.d) == 1 and len(list(p.d)[0]) == 1 and atoms(p)[0][0] in INT:
                        chain.append(atoms(p)[0][0])
                        p = atoms(p)[0][1]
                    if not chain or len(p.d) != 1:
                        continue
                    (m, _), = p.d.items()
                    options = []                    # (direction, whose derivative, what is left)
                    for b, e in m:
                        rest = mono(tuple(t for t in ((b, e - 1), *(t for t in m if t[0] != b)) if t[1]))
                        if b[0] in COORD:
                            options.append((b[0], b[1], rest))
                            i = atoms(b[1])
                            if len(b[1].d) == 1 and len(i) == 1 and i[0][0] in COORD:
                                options.append((i[0][0], atom(b[0], i[0][1]), rest))
                        options += [(a[0], a[1], rest) for a, r in self.eqs.items() if a[0] in COORD and b in atoms(r.right)]
                    for dx, f, rest in options:
                        if any(INT[c][0] == dx for c in chain):
                            F = f * rest
                            key = (dx, tuple(chain), F)
                            if key in seen or len(seen) > 400:
                                continue
                            seen.add(key)
                            left = atom(dx, F)
                            for c in reversed(chain):
                                left = atom(c, left)
                            at = next(i for i, c in enumerate(chain) if INT[c][0] == dx)
                            G = F
                            for c in reversed(chain[at + 1:]):
                                G = atom(c, G)
                            right = atom(INT[chain[at]][2], G) - atom(INT[chain[at]][1], G)
                            for c in reversed(chain[:at]):
                                right = atom(c, right)
                            l, s1 = self.normal(left)
                            r, s2 = self.normal(right)
                            # l - r = (left - right) - s1 + s2
                            inst = Inst(left, right, "_".join(chain) + "_of_" + dx, (F,))
                            out.append((l - r, [(ONE, inst)] + [(-q, t) for q, t in s1] + s2))
                            new.append(l - r)
            todo = new
        return [r for r in out if r[0].d]

    def cancel(self, g, rounds=4, cap=6000):
        """g as a sum of multiples of relations and conditions."""
        rel = [(r.left - r.right, [(ONE, r)]) for r in self.relations(g)] + self.hyps + self.by_parts(g)
        polys = [q for q, _ in rel]
        pool, label, seen, looked = [], [], set(), set()
        todo = [m for m, _ in g.key]
        sp = Span()
        top = max([degree(m) for m in g.d], default=0) + 2
        for _ in range(rounds):
            new = {}
            for m in todo:
                looked.add(m)
                for i, q in enumerate(polys):
                    for n in q.d:
                        k = mdiv(m, n)
                        if k is None or (i, k) in seen:
                            continue
                        seen.add((i, k))
                        v = mono(k) * q
                        if max(map(degree, v.d)) > top:
                            continue
                        sp.add(v, len(pool))
                        pool.append(v)
                        label.append((k, i))
                        new.update((x, 1) for x in v.d if x not in looked)
                        if len(pool) > cap:
                            raise Fail("no combination found")
            how = sp.express(g)
            if how is not None:
                mult = {}
                for j, c in how.items():
                    k, i = label[j]
                    mult[i] = mult.get(i, ZERO) + mono(k, c)
                return [(q * m, r) for i, q in mult.items() if q.d for m, r in rel[i][1]]
            todo = list(new)
            if not todo:
                break
        raise Fail("no combination found")

    def clear(self, p):
        """Multiply p by its denominators: (p', factors, steps), p * factors = p' + sum of steps."""
        factors, steps = [], []
        for _ in range(12):
            inv = [a for a in atoms(p) if a[0] == "inv"]
            if not inv:
                break
            a = inv[-1]
            k = max(split_atom(p, a))
            factors.append((a[1], k))
            steps = [(q * a[1] ** k, r) for q, r in steps]
            new = extra = ZERO
            for e, c in split_atom(p, a).items():
                new = new + c * a[1] ** (k - e)
                for j in range(e):                  # c a^e d^k - c d^(k-e) = ... (d a - 1)
                    extra = extra + c * a[1] ** (k - e) * (a[1] * of_atom(a)) ** j
            steps.append((extra, Inst(a[1] * of_atom(a), ONE, "mul_inv", (a[1],), (("Ne", a[1]),))))
            p, more = self.normal(new)
            steps += more
        return p, factors, steps

    def use(self, h, proof):
        """Add  h = 0  as a condition, after tidying it up and clearing denominators."""
        q, steps = self.normal(h)
        q, fac, more = self.clear(q)
        k = ONE
        for d, e in fac:
            k = k * d ** e
        if q.d and all(q != p for p, _ in self.hyps):
            self.hyps.append((q, [(k * m, r) for m, r in proof] + [(-k * m, r) for m, r in steps] + [(-m, r) for m, r in more]))

    def differentiate(self, given):
        """A condition that holds everywhere may be differentiated on both sides."""
        if not hasattr(self, "level"):
            self.level = [(n, h, ()) for n, h in given] + [(r.args[0], r.left - r.right, ()) for r in self.eqs.values()]
        level, self.level = self.level, []
        for n, h, ds in level:
            for d in self.fields:
                if self.depends(h, COORD[d]):
                    dh = atom(d, h)
                    self.level.append((n, dh, (d, *ds)))
                    keep, self.eqs, self.memo = (self.eqs, self.memo), {}, {}
                    q, steps = self.normal(dh)
                    self.eqs, self.memo = keep
                    self.use(q, [(ONE, Inst(dh, ZERO, "given", (n, d, *ds)))] + [(-k, r) for k, r in steps])

    def prove(self, left, right):
        """(factors, steps) with (left - right) * factors = sum of multiplier * (left - right of a formula)."""
        g, given = left - right, self.given
        self.hints = {"x": [antiderivative_in(right)]} if any(a[0] == "Int" for a in atoms(left)) else {}
        for q in (g, *(h for _, h in given), *(r.right for r in self.eqs.values())):
            self.scan(q)
        self.hyps = []
        for n, h in given:
            self.use(h, [(ONE, Inst(h, ZERO, "given", (n,)))])
        p, steps = self.normal(g)
        return self.finish(p, steps, given)

    def finish(self, p, steps, given=()):
        p, factors, more = self.clear(p)
        for d, e in factors:
            steps = [(q * d ** e, r) for q, r in steps]
        steps = steps + more
        if p.d:
            tries = [(0, 4, 3000)]
            if given or self.eqs:
                tries += [(0, 5, 3000), (0, 6, 4000)] * bool(self.fields) + [(j, 5, 6000) for j in (1, 2) if self.ne] + [(0, 6, 20000)]
            for j, rounds, cap in tries:
                k = ONE
                for d in self.ne:
                    k = k * d ** j
                if rounds == 5 and self.fields or cap == 20000:
                    self.differentiate(given)
                try:
                    found = self.cancel(p * k, rounds, cap)
                except Fail:
                    continue
                if j:
                    factors += [(d, j) for d in self.ne]
                    steps = [(q * k, r) for q, r in steps]
                steps += found
                break
            else:
                raise Fail("no combination found")
        return factors, merge(steps)


def merge(steps):
    out, order = {}, []
    for q, r in steps:
        k = (r.name, r.left, r.right)
        if k not in out:
            out[k] = [ZERO, r]
            order.append(k)
        out[k][0] = out[k][0] + q
    return [(q, r) for q, r in (out[k] for k in order) if q.d]


def mdiv(m, n):
    d = dict(m)
    for a, e in n:
        if d.get(a, 0) < e:
            return None
        d[a] -= e
    return tuple((a, d[a]) for a, _ in m if d[a])


class Span:
    """Exact elimination that remembers how each row was built."""
    def __init__(self):
        self.rows = {}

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
                    if b in self.rows:
                        todo.append(b)
                else:
                    v.pop(b, None)
            for b, x in h.items():
                how[b] = how.get(b, 0) - c * x
        return v, {k: x for k, x in how.items() if x}

    def add(self, p, label):
        v, how = self.reduce(p.d, {label: Fraction(1)})
        if v:
            lead = max(v, key=lambda m: (degree(m), tuple((akey(a), e) for a, e in m)))
            c = v[lead]
            self.rows[lead] = {a: x / c for a, x in v.items()}, {k: x / c for k, x in how.items()}

    def express(self, p):
        v, how = self.reduce(p.d, {})
        return None if v else {k: -x for k, x in how.items()}


def solve_linear(target, vectors, slack=()):
    sp = Span()
    for i, v in enumerate(slack):
        sp.add(v, ("slack", i))
    for i, v in enumerate(vectors):
        if v is not None and v.d:
            sp.add(v, i)
    sol = sp.express(target)
    return sol and {i: c for i, c in sol.items() if not isinstance(i, tuple)}


def swap_atoms(p, f):
    """Rebuild p with every atom a replaced by f(a), if f(a) is not None."""
    out = ZERO
    for m, c in p.d.items():
        t = lift(c)
        for a, e in m:
            r = f(a)
            if r is None:
                r = of_atom(a) if a[0] == "v" else atom(a[0], *(swap_atoms(q, f) for q in a[1:]))
            t = t * r ** e
        out = out + t
    return out


def antiderivative_in(right):
    """Read a candidate F off the goal  Int p = F(b) - F(a): keep the terms with b, put x for b."""
    f = lambda a: var("x") if a == ("v", "b") else a[1] if a[0] == "at1" else None
    keep = ZERO
    for m, c in right.d.items():
        t = mono(m, c)
        if swap_atoms(t, f) != t:
            keep = keep + swap_atoms(t, f)
    return keep


def check(left, right, factors, steps):
    """Add the vectors up again, also inside the formulas that carry their own small proof."""
    g = left - right
    for d, k in factors:
        g = g * d ** k
    return g == sum((q * (r.left - r.right) for q, r in steps), ZERO) and all(check(*r.sub) for _, r in steps if r.sub)
