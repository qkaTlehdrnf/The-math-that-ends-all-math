"""Write the 1000 proofs as Lean 4 files and let Lean check every one of them.

A proof here is exactly the sum of vectors that was found:
    (left - right) * factors = m1 * (l1 - r1) + m2 * (l2 - r2) + ...
Every l = r gets its own line, justified by one formula of Basic.lean, and the
big equation itself is a plain polynomial identity (the lemmas k0, k1, ...).
"""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import lcm

from engine import AT, COORD, INT, check
from load import load, prover
from poly import ONE, ZERO, degree, atom, atoms, of_atom, source, var

LEAN = os.environ.get("LEAN", "/opt/lean/lean-4.22.0-linux/bin/lean")
OPS = {"Int": "Itg"}
K = "𝕂"
CONST = {"D": "C", "Dx": "Cx", "Dy": "Cy", "Dz": "Cz", "Dt": "Ct", "at0": "C", "at1": "C", "Int": "C",
         "X0": "Cx", "X1": "Cx", "Ix": "Cx", "Y0": "Cy", "Y1": "Cy", "Iy": "Cy", "Z0": "Cz", "Z1": "Cz", "Iz": "Cz"}
SIDE = {"Ne": "Ok", "Pos": "IsPos", "Nat": "IsNat", "Const": "C", "Constx": "Cx", "Consty": "Cy", "Constz": "Cz", "Constt": "Ct"}


class Ring:
    """Polynomial identities, proved once each."""
    def __init__(self): self.names, self.out = {}, []

    def lemma(self, text):
        if text not in self.names:
            self.names[text] = f"ring{len(self.names)}"
            self.out.append(f"theorem {self.names[text]} {text}")
        return self.names[text]


class Proof:
    def __init__(self, ring, N, name, calc):
        self.ring, self.N, self.dens, self.table, self.ids = ring, N, {1}, [], {}
        self.sides, self.laws, self.count = {}, {}, 0
        self.lines, self.memo, self.name, self.calc = [], {}, name, calc

    # ---------- text of polynomials; «k» stands for atom number k ----------
    def num(self, c):
        self.dens.add(c.denominator)
        k = c * self.N
        s = f"({abs(c)} : {K})" if c.denominator == 1 else f"({abs(k)} : {K}) * iN"
        return ("-" if c < 0 else "") + s

    def token(self, a):
        if a not in self.ids:
            self.ids[a] = len(self.table)
            self.table.append(a)
        return f"«{self.ids[a]}»"

    def p(self, p):
        out = []
        if len(p.d) == 1 and degree(p.key[0][0]) == 1 and p.key[0][1] == 1: return self.token(atoms(p)[0])
        for m, c in p.key:
            s = " * ".join(self.token(a) + (f" ^ {e}" if e > 1 else "") for a, e in m)
            out.append(f"({self.num(c)})" if not m else s if c == 1 else f"({self.num(c)}) * {s}")
        return "(" + (" + ".join(out) or f"(0 : {K})") + ")"

    def s(self, p): return self.tree(source(p))

    def tree(self, t):
        if t[0] == "=": return self.p(t[1])
        if t[0] == "^": return f"({self.tree(t[1])} ^ {t[2][1].const()})"
        if t[0] == "-" and t[1] == ("=", ZERO): return f"(-{self.tree(t[2])})"
        return f"({self.tree(t[1])} {t[0]} {self.tree(t[2])})"

    def real(self, s):
        """Put the atoms back in."""
        return re.sub(r"«(\d+)»", lambda m: self.atom(self.table[int(m[1])]), s)

    def atom(self, a):
        if a[0] == "v":
            if a[1] == "pi": return "Fn.pi"
            return a[1]
        args = " ".join(self.real(self.p(q)) for q in a[1:])
        return f"({OPS.get(a[0], a[0]) if a[0] in COORD or a[0] in AT or a[0] in INT else a[0]} {args})"

    # ---------- pieces of proof ----------
    def eq(self, l, r, given=(), combine=None):
        """Proof of l = r as a polynomial identity (given: pairs (statement, proof))."""
        text = " ; ".join([l, r, *(g for g, _ in given), *(combine or ())[:2]])
        if l == r and not given: return "rfl"
        order = list(dict.fromkeys(re.findall(r"«\d+»", text)))
        names = {t: f"x{i}" for i, t in enumerate(order)}
        sub = lambda s: re.sub(r"«\d+»", lambda m: names[m[0]], s)
        iN = "iN" in text
        vs = (["iN"] if iN else []) + list(names.values())
        head = f"{{{K} : Type}} [CommRing {K}]" + (f" ({' '.join(vs)} : {K})" if vs else "")
        head += f" (hN : ({self.N} : {K}) * iN = 1)" if iN else ""
        head += "".join(f" (g{i} : {sub(g)})" for i, (g, _) in enumerate(given))
        proof = "by grind"
        if combine:
            g, total, tail = combine
            h2 = head.split(" (g0 :")[0]
            k = self.ring.lemma(f"{h2} : {sub(g)} = {sub(total)} := by grind")
            proof = "by" + tail % " ".join([k, *vs, *(["hN"] if iN else [])])
        k = self.ring.lemma(f"{head} : {sub(l)} = {sub(r)} := {proof}")
        args = (["iN"] if iN else []) + [self.real(t) for t in order] + (["hN"] if iN else []) + [q for _, q in given]
        return f"({k} {' '.join(args)})" if args else f"({k} (𝕂 := {K}))"

    def side(self, kind, p):
        s = (f"{SIDE[kind]} {self.real(self.p(p))}")
        if s not in self.sides: self.sides[s] = (f"side{len(self.sides)}", kind, p)
        return self.sides[s][0]

    def law(self, name, text):
        self.laws[name] = text
        return name

    def der(self, d): return self.law("h" + d, f"Der {d} {CONST[d]} {COORD[d]}")
    def ev(self, e): return self.law("h" + e, f"Ev {e} {CONST[e]} {AT[e][0]} {AT[e][1]}")
    def integral(self, i):
        d, lo, hi, _ = INT[i]
        return self.law("h" + i, f"Integral {OPS.get(i, i)} {d} {lo} {hi} {CONST[i]}")
    def swap(self, a, b): return self.law(f"w{a}{b}", f"Swap {a} {b}")

    def chainrule(self, l, l2, term, r2, r):
        """l = l2 (ring), l2 = r2 (term), r2 = r (ring)."""
        out, a, b = term, self.eq(l, l2), self.eq(r2, r)
        if a != "rfl": out = f"({a}).trans ({out})"
        if b != "rfl": out = f"({out}).trans ({b})"
        return out

    def inst(self, i):
        """One line of the proof: i.left = i.right."""
        n, A, p = i.name, i.args, self.p
        T = lambda q: self.real(p(q))
        l, r = p(i.left), p(i.right)
        sides = [self.side(*s) for s in i.side] if not n.startswith(("pw", "mul_pw", "inv_pw")) else []
        f = lambda op, *q: self.token((op, *q))
        arg = atoms(i.left)[0][1] if len(i.left.d) == 1 and atoms(i.left)[0][0] != "v" else None
        P = arg is not None and p(arg)
        go = lambda term, rhs, lhs=l: self.chainrule(l, lhs, term, rhs, r)
        if n == "given": return self.given(i)
        if n == "inside":
            a, k = atoms(i.left)[0], A[0]
            pre = " ".join(T(q) for q in a[1:k])
            post = " ".join(T(q) for q in a[k + 1:])
            op = OPS.get(a[0], a[0])
            return f"congrArg (fun t => {op} {pre} t {post}) ({self.proved(*i.sub)})"
        if "_of_" in n: return self.parts(n, A[0], r)
        if n == "fubini": return go(f"{self.swap('Ix', 'Iy')} {T(A[0])}", r)
        if n == "fubini'": return go(f"{self.swap('Iy', 'Ix')} {T(A[0])}", r)
        op, _, rest = n.partition("_")
        if op in COORD: return self.derive(op, rest, A, sides, P, l, r, go, f, T)
        if op in AT:
            h = self.ev(op)
            if rest in COORD or rest in INT or rest in AT: return f"{self.swap(op, rest)} {T(A[0])}"
            e = lambda q: f(op, q)
            if rest == "const": return f"{h}.const {T(A[0])} {sides[0]}"
            if rest == "x": return f"{h}.x"
            if rest in ("add", "mul"):
                o = {"add": "+", "mul": "*"}[rest]
                return go(f"{h}.{rest} {self.real(P)} {T(A[0])} {T(A[1])} {self.eq(P, f'{p(A[0])} {o} {p(A[1])}')}", f"{e(A[0])} {o} {e(A[1])}")
            return f"{h}.{rest} {' '.join(T(q) for q in A)} {' '.join(sides)}"
        if op in INT:
            h = self.integral(op)
            e = lambda q: f(op, q)
            if rest == "zero": return f"{h}.zero"
            if rest == "add":
                return go(f"{h}.add {self.real(P)} {T(A[0])} {T(A[1])} {self.eq(P, f'{p(A[0])} + {p(A[1])}')}", f"{e(A[0])} + {e(A[1])}")
            if rest == "scale":
                return go(f"{h}.scale {self.real(P)} {T(A[0])} {T(A[1])} {self.eq(P, f'{p(A[0])} * {p(A[1])}')} {sides[0]}", f"{p(A[0])} * {e(A[1])}")
            F, (d, lo, hi, _) = A[0], INT[op]
            return go(f"(congrArg {OPS.get(op, op)} ({self.proved(*i.sub)})).symm.trans ({h}.ftc {T(F)})", f"{f(hi, F)} - {f(lo, F)}")
        if n == "sin_sq_add_cos_sq": return go(f"Fn.sin_sq_add_cos_sq {T(A[0])}", r, f"{f('sin', A[0])} ^ 2 + {f('cos', A[0])} ^ 2")
        if n == "sq_sqrt": return f"Fn.sq_sqrt {T(A[0])} {sides[0]}"
        if n == "mul_inv": return go(sides[0], r, f"{p(A[0])} * {f('inv', A[0])}")
        return self.formula(n, A, sides, P, l, r, go, f, T)

    def half(self, term, twice, l, r):
        """From  2 * l = twice  to  l = r."""
        h = self.p(ONE / 2)
        return self.chainrule(l, l, f"halve {self.eq(f'2 * {h}', f'(1 : {K})')} {term}", f"{h} * {twice}", r)

    def formula(self, n, A, sides, P, l, r, go, f, T):
        p, E = self.p, self.eq
        q = A[0] if A else None
        X = self.real(P)
        if n in ("sin_zero", "cos_zero", "exp_zero", "log_one", "sqrt_one", "sqrt_zero"): return go(f"{n} {X} {E(P, p(ONE if 'one' in n else ZERO))}", r)
        if n in ("sin_add", "cos_add"):
            a, b = A
            s, c = (lambda t: f("sin", t)), (lambda t: f("cos", t))
            return go(f"{n} {X} {T(a)} {T(b)} {E(P, f'{p(a)} + {p(b)}')}", f"{s(a)} * {c(b)} + {c(a)} * {s(b)}" if n[0] == "s" else f"{c(a)} * {c(b)} - {s(a)} * {s(b)}")
        if n in ("sin_neg", "cos_neg"): return go(f"{n} {X} {T(q)} {E(P, f'-{p(q)}')}", f"-{f('sin', q)}" if n[0] == "s" else f("cos", q))
        if n.endswith("half_pi"):
            i = var("pi") / 2
            h = E(P, f"{p(q)} + {p(i)}") if "add" in n else E(p(q), f"{P} + {p(i)}")
            rhs = {"sin_add": f("cos", q), "cos_add": "-" + f("sin", q), "sin_sub": "-" + f("cos", q), "cos_sub": f("sin", q)}[n[:7]]
            return go(f"{n} {X} {T(q)} {T(i)} {h} {E(f'2 * {p(i)}', p(var('pi')))}", rhs)
        if "_pi_" in n:
            k = int(n.split("_")[2])
            rhs = {"sin6": p(ONE), "cos6": f("sqrt", ONE * 3), "sin4": f("sqrt", ONE * 2), "cos4": f("sqrt", ONE * 2), "sin3": f("sqrt", ONE * 3), "cos3": p(ONE)}[n[:3] + str(k)]
            word = {6: "six", 4: "four", 3: "three"}[k]
            return self.half(f"(Fn.{n[:3]}_pi_{word} {X} {E(f'{k} * {P}', p(var('pi')))})", rhs, l, r)
        if n == "exp_add": return go(f"exp_add {X} {T(A[0])} {T(A[1])} {E(P, f'{p(A[0])} + {p(A[1])}')}", f"{f('exp', A[0])} * {f('exp', A[1])}")
        if n == "exp_neg": return go(f"exp_neg {X} {T(q)} {E(P, f'-{p(q)}')}", r)
        if n == "exp_log": return f"Fn.exp_log {T(q)} {sides[0]}"
        if n == "log_exp": return f"Fn.log_exp {T(q)}"
        if n in ("log_mul", "sqrt_mul"):
            o, g = (" + ", "log") if n[0] == "l" else (" * ", "sqrt")
            return go(f"{n} {X} {T(A[0])} {T(A[1])} {E(P, f'{p(A[0])} * {p(A[1])}')} {sides[0]} {sides[1]}", f(g, A[0]) + o + f(g, A[1]))
        if n in ("log_div", "sqrt_div"):
            x, y = A
            v = x * (1 / y.const())
            head = f"{n} {X} {T(x)} {T(y)} {E(p(x), f'{P} * {p(y)}')} {self.side('Pos', v)} {sides[1]}"
            if n == "log_div": return go(head, f"{f('log', x)} - {f('log', y)}")
            return go(head + " " + self.side("Pos", atom("sqrt", y)), f"{f('sqrt', x)} * {f('inv', atom('sqrt', y))}")
        if n in ("log_inv", "sqrt_inv"): return go(f"Fn.{n} {T(q)} {sides[0]}", "-" + f("log", q) if n[0] == "l" else f("inv", atom("sqrt", q)))
        if n == "log_pw": return go(f"Fn.log_pw {T(q)} {T(A[1])} {sides[0]}", f"{p(A[1])} * {f('log', q)}")
        if n == "log_sqrt": return self.half(f"(Fn.log_sqrt' {T(q)} {sides[0]})", f("log", q), l, r)
        if n == "sqrt_sq": return go(f"sqrt_sq {X} {T(q)} {E(P, f'{p(q)} ^ 2')} {sides[0]}", p(q))
        if n == "inv_num": return f"Fn.inv_of {X} {self.real(r)} {E(f'{P} * {r}', f'(1 : {K})')}"
        if n == "inv_scale":
            c, m = A
            return go(f"inv_scale {X} {T(c)} {T(m)} {T(1 / c.const() * ONE)} {E(P, f'{p(c)} * {p(m)}')} {E(f'{p(c)} * {p(ONE * (1 / c.const()))}', f'(1 : {K})')}", f"{f('inv', m)} * {p(ONE * (1 / c.const()))}")
        if n == "inv_inv": return f"inv_inv {T(q)} {sides[0]}"
        if n == "inv_mul": return go(f"inv_mul {X} {T(A[0])} {T(A[1])} {E(P, f'{p(A[0])} * {p(A[1])}')}", f"{f('inv', A[0])} * {f('inv', A[1])}")
        if n == "inv_clear":                        # args: p, d^k, p d^k
            d = next(s[2] for s in self.sides.values() if s[0] == sides[0])
            k = next(k for k in range(1, 9) if d ** k == A[1])
            e = f"{p(d)} ^ {k}"
            ok = (f"{p(d)} * {f('inv', d)} = (1 : {K})", sides[0])
            return go(f"inv_clear {X} ({self.real(e)}) {T(A[2])} {E(p(A[2]), f'{P} * {e}', [ok])} (ok_pow {T(d)} {k} {sides[0]})", f"{e} * {f('inv', A[2])}")
        return self.power(n, A, P, l, r, go, f, T)

    def power(self, n, A, P, l, r, go, f, T):
        p, E, X = self.p, self.eq, self.real(P)
        w = lambda a, b: f("pw", a, b)
        ex = atoms(self.now.left)[0][2]
        nat = any(s[0] == "Nat" for s in self.now.side)
        S = lambda k, q: self.side(k, q)
        two = lambda a, b: f"(.inr ⟨{S('Nat', a)}, {S('Nat', b)}⟩)" if nat else f"(.inl {S('Pos', A[0])})"
        if n == "one_pw": return f"Fn.one_pw {T(ex)}"
        if n == "pw_zero": return f"pw_zero {T(A[0])} {T(ex)} {E(p(ex), p(ZERO))}"
        if n == "pw_succ": return go(f"pw_succ {X} {T(ex)} {T(A[1])} {E(p(ex), f'{p(A[1])} + 1')} {two(A[1], ONE)}", f"{w(*A)} * {P}")
        if n == "pw_pred":
            a = ex + 1
            return go(f"pw_pred {X} {T(ex)} {T(a)} {E(p(a), f'{p(ex)} + 1')} {two(ex, ONE)} {S('Ne', A[0])}", f"{w(A[0], a)} * {f('inv', A[0])}")
        if n == "pw_add": return go(f"pw_add {X} {T(ex)} {T(A[1])} {T(A[2])} {E(p(ex), f'{p(A[1])} + {p(A[2])}')} {two(A[1], A[2])}", f"{w(A[0], A[1])} * {w(A[0], A[2])}")
        if n == "pw_neg": return go(f"pw_neg {X} {T(ex)} {T(A[1])} {E(p(ex), f'-{p(A[1])}')} {S('Pos', A[0])}", r)
        if n == "mul_pw":
            s = f"(.inr {S('Nat', A[2])})" if nat else f"(.inl ⟨{S('Pos', A[0])}, {S('Pos', A[1])}⟩)"
            return go(f"mul_pw' {X} {T(A[0])} {T(A[1])} {T(A[2])} {E(P, f'{p(A[0])} * {p(A[1])}')} {s}", f"{w(A[0], A[2])} * {w(A[1], A[2])}")
        if n == "inv_pw": return go(f"Fn.inv_pw {T(A[0])} {T(A[1])} " + (f"(.inr {S('Nat', A[1])})" if nat else f"(.inl {S('Pos', A[0])})"), r)
        if n == "pw_pw":
            k = A[1] * A[2]
            return go(f"pw_pw {T(A[0])} {T(A[1])} {T(A[2])} {T(k)} {E(p(k), f'{p(A[1])} * {p(A[2])}')} {S('Pos', A[0])}", w(A[0], k))
        raise KeyError(n)

    def derive(self, d, rest, A, sides, P, l, r, go, f, T):
        p, h = self.p, self.der(d)
        D = lambda q: f(d, q)
        u = A[0] if A else None
        X = self.real(P)
        if rest in COORD or rest in INT: return f"{self.swap(d, rest)} {T(u)}"
        if rest == "const": return f"{h}.const {T(u)} {sides[0]}"
        if rest == "x": return f"{h}.x"
        if rest == "add": return go(f"{h}.add {X} {T(u)} {T(A[1])} {self.eq(P, f'{p(u)} + {p(A[1])}')}", f"{D(u)} + {D(A[1])}")
        if rest == "scale": return go(f"{h}.scale {X} {T(u)} {T(A[1])} {self.eq(P, f'{p(u)} * {p(A[1])}')} {sides[0]}", f"{p(u)} * {D(A[1])}")
        if rest == "mul": return go(f"{h}.mul {X} {T(u)} {T(A[1])} {self.eq(P, f'{p(u)} * {p(A[1])}')}", f"{D(u)} * {p(A[1])} + {p(u)} * {D(A[1])}")
        if rest == "sqrt":
            i = f("inv", atom("sqrt", u))
            return self.half(f"({h}.sqrt' {T(u)} {sides[0]})", f"({D(u)} * {i})", l, r)
        rhs = {"sin": lambda: f"{f('cos', u)} * {D(u)}", "cos": lambda: f"-{f('sin', u)} * {D(u)}", "exp": lambda: f"{f('exp', u)} * {D(u)}",
               "log": lambda: f"{D(u)} * {f('inv', u)}", "inv": lambda: f"-{D(u)} * {f('inv', u)} ^ 2",
               "pw": lambda: f"{p(A[1])} * {f('pw', u, A[1])} * {f('inv', u)} * {D(u)}"}[rest]()
        return go(f"{h}.{rest} {' '.join(T(q) for q in A)} {' '.join(sides)}", rhs)

    def parts(self, n, F, r):
        """Int ... Int D(F) = Int ... (F at one end - F at the other)."""
        chain, _, d = n.partition("_of_")
        chain = chain.split("_")
        at = next(i for i, c in enumerate(chain) if INT[c][0] == d)
        term, G = None, F                           # move D out past the inner integrals
        for c in reversed(chain[at + 1:]):
            step = f"(Eq.symm ({self.swap(d, c)} {self.real(self.p(G))}))"
            term = step if term is None else f"(congrArg {c} {term}).trans {step}"
            G = atom(c, G)
        I, (_, lo, hi, _) = chain[at], INT[chain[at]]
        ftc = f"({self.integral(I)}.ftc {self.real(self.p(G))})"
        term = ftc if term is None else f"(congrArg {OPS.get(I, I)} ({term})).trans {ftc}"
        right = atom(hi, G) - atom(lo, G)
        term = f"({term}).trans {self.eq(f'{self.token((hi, G))} - {self.token((lo, G))}', self.p(right))}"
        for c in reversed(chain[:at]):
            term, right = f"congrArg {c} ({term})", atom(c, right)
        return term

    def given(self, i):
        k, *ds = i.args
        l, r = self.conds[k]
        L, R = self.s(l), self.s(r)
        if not ds and k in self.rules:
            return self.chainrule(self.p(i.left), L, k, R, self.p(i.right))
        h = i.left
        for _ in ds: h = atoms(h)[0][1]
        term = f"is_zero {k} {self.eq(self.p(h), f'{L} - {R}')}"
        for d in reversed(ds): term = f"(congrArg {d} ({term})).trans {self.der(d)}.zero"
        return term

    def proved(self, left, right, factors, steps):
        """The equation left = right, from a sum of multiples of formulas: a small Lean theorem of its own."""
        L, R = self.p(left), self.p(right)
        return self.lemma(f"{self.real(L)} = {self.real(R)}", self.body(L, R, factors, steps))

    def lemma(self, statement, proof):
        """Write a small theorem; give back how to use it."""
        if proof in self.conds or proof in self.laws: return proof
        if statement not in self.memo:
            head, args = self.binder(statement + " " + proof)
            name = f"{self.name}_{len(self.memo)}"
            self.lines.append(f"theorem {name} {head} : {statement} := {proof}")
            self.memo[statement] = f"({name} {' '.join(args)})"
        return self.memo[statement]

    def body(self, L, R, factors, steps):
        """Proof of L = R: the sum of vectors, checked as an identity in plain variables (Ring.combine)."""
        uses = []
        for q, i in steps:
            self.now = i
            uses.append(self.lemma(f"{self.real(self.p(i.left))} = {self.real(self.p(i.right))}", self.inst(i)))
        if not steps: return self.eq(L, R)
        g = f"({L} - {R})"
        for d, k in factors: g = f"({g} * {self.p(d)} ^ {k})"
        total = " + ".join(f"{self.p(q)} * ({self.p(i.left)} - {self.p(i.right)})" for q, i in steps)
        oks = [(f"{self.p(d)} * {self.token(('inv', d))} = (1 : {K})", self.side("Ne", d)) for d, _ in factors]
        hyps = [(f"{self.p(i.left)} = {self.p(i.right)}", u) for (_, i), u in zip(steps, uses)]
        z = "(%s).trans ?_"
        for j in reversed(range(len(factors))): z = f"cancel {factors[j][1]} g{len(hyps) + j} ({z})"
        n = len(hyps)
        tail = f"\n  refine of_sub ({z})" + "".join(f"\n  refine plus ?_ (mz _ g{j})" for j in range(n - 1, 0, -1)) + "\n  exact mz _ g0"
        return self.eq(L, R, hyps + oks, (g, total, tail))

    def theorem(self, goal, result):
        l, r, hyps, rewrite = goal
        self.conds = {n: (a, b) for n, a, b in hyps} | {n: (of_atom(a), b) for n, a, b in rewrite}
        self.rules = {n for n, _, _ in rewrite}
        self.hyp = {n: f"{self.real(self.s(a))} = {self.real(self.s(b))}" for n, (a, b) in self.conds.items()}
        L, R = self.s(l), self.s(r)
        self.statement = f"{self.real(L)} = {self.real(R)}"
        proof = self.body(L, R, *result)
        head, self.args = self.binder(" ".join([self.statement, proof, *self.hyp]), "\n    ")
        return "\n".join(self.lines) + f"\ntheorem {self.name} {head} :\n    {self.statement} :=\n  {proof}\n"

    def binder(self, text, sep=" "):
        """Everything the text talks about, as arguments of a theorem."""
        W = lambda t: set(re.findall(r"(?<![\w.'])[A-Za-z]\w*'?", t))
        words = W(text)
        self.sidehyp = {n: s for s, (n, _, _) in self.sides.items()}
        facts = [(n, s) for group in (self.laws, self.hyp, self.sidehyp) for n, s in group.items() if n in words]
        for _, s in facts: words |= W(s)
        calc = {*OPS.values(), *COORD, *AT, *INT} - {"Int"} if self.calc else set()
        ops = [o for o in dict.fromkeys(OPS.get(o, o) for o in [*COORD, *AT, *INT]) if o in calc & words]
        cs = [c for c in dict.fromkeys(CONST.values()) if c in words and self.calc]
        names = {a[1] for a in self.every()} | {w for t in self.laws.values() for w in t.split() if w in ("x", "y", "z", "t", "a", "b", "c", "d", "e", "k")}
        vs = sorted((names - {"pi"}) & words)
        iN = "iN" in words
        head = f"{{{K} : Type}} [CommRing {K}] [Fn {K}]" + (f" ({' '.join(ops)} : {K} → {K})" if ops else "") + (f" ({' '.join(cs)} : {K} → Prop)" if cs else "")
        head += (f" ({' '.join(vs)} : {K})" if vs else "") + (f" (iN : {K}) (hN : ({self.N} : {K}) * iN = 1)" if iN else "")
        head += "".join(f"{sep}({n} : {s})" for n, s in facts)
        self.vars, self.iN = vs, iN
        return head, [*ops, *cs, *vs, *(["iN", "hN"] if iN else []), *(n for n, _ in facts)] or [f"(𝕂 := {K})"]

    def every(self):
        seen, todo = set(), list(self.table)
        while todo:
            a = todo.pop()
            if a in seen: continue
            seen.add(a)
            if a[0] != "v": todo += [b for q in a[1:] for b in atoms(q)]
        return [a for a in seen if a[0] == "v"]


def export(t, k, ring):
    """Lean text for theorem number k, and the names of the lemmas that state it."""
    out, names, made = [], [], []
    for j, (lab, *goal) in enumerate(t.goals):
        l, r, hyps, rewrite = goal
        result = prover(t, hyps, rewrite).prove(l, r)
        assert check(l, r, *result)
        probe = Proof(Ring(), 1, "x", t.kind in ("calc", "vcalc", "ns"))
        probe.theorem(goal, result)
        name = f"t{k}" + (f"_{'abcdefghijklmnop'[j]}" if len(t.goals) > 1 else "")
        pr = Proof(ring, lcm(*probe.dens), name, probe.calc)
        out.append(pr.theorem(goal, result))
        names.append(name)
        made.append((lab, pr, goal))
    if t.states:
        out.append(whole(t, k, made, names))
        names.append(f"t{k}")
    return f"/- {k}. {t.name}: {t.claim}" + (f"   (when {'; '.join(t.conds)})" if t.conds else "") + (f"   [{t.states}]" if t.states else "") + " -/\n" + "\n".join(out), names, made


def whole(t, k, made, names):
    """Put 'start' and 'next step' together: the claim for every n, by induction."""
    base = [(pr, g, n) for (lab, pr, g), n in zip(made, names) if lab == "처음"]
    step = [(pr, g, n) for (lab, pr, g), n in zip(made, names) if lab == "다음"]
    seq = [a[1] for _, a, _ in base[0][1][3]]
    put = lambda s, at: re.sub(r"(?<![\w.'«])([a-z])('?)(?![\w'.])", lambda m: f"({m[1]} ({at} + 1))" if m[2] else f"({m[1]} {at})" if m[1] in seq else m[0], s)
    allv = sorted({v.rstrip("'") for pr, _, _ in base + step for v in pr.vars})
    fixed = [v for v in allv if v not in seq]
    N = lcm(*(pr.N for pr, _, _ in base + step if pr.iN)) if any(pr.iN for pr, _, _ in base + step) else 1
    hyp, arg = {}, {}
    def need(text):
        if text not in hyp: hyp[text] = f"q{len(hyp)}"
        return hyp[text]
    def use(pr, g, name, at, ih=None):
        """Apply the base or step lemma at the sequences."""
        fix = (lambda s: re.sub(r"\((\d+) : 𝕂\) \* iN", lambda m: f"({m[1]} : 𝕂) * i{pr.N}", s).replace("iN", f"i{pr.N}"))
        inv[pr.N] = pr.iN or inv.get(pr.N, False)
        a = []
        for v in pr.vars: a.append(f"({v[0]} ({at} + 1))" if v.endswith("'") else f"({v} {at})" if v in seq else v)
        if pr.iN: a += [f"i{pr.N}", f"j{pr.N}"]
        for n, s in pr.hyp.items():
            if n.startswith("ih"): a.append(ih[int(n[2:])])
            elif n in {x for x, _, _ in g[3]}:
                a.append(need(put(fix(s), "0")) if at == "0" else f"({need('∀ k : Nat, ' + put(fix(s), 'k'))} {at})")
            else: a.append(need(fix(s)))
        for n, s in pr.sidehyp.items():
            s = fix(s)
            a.append(f"({need('∀ k : Nat, ' + put(s, 'k'))} {at})" if put(s, "k") != s else need(s))
        return f"{name} " + " ".join(a)
    inv = {}
    claims = [(pr, put(re.sub("iN", f"i{pr.N}", pr.statement), "k")) for pr, _, _ in base]
    B = [use(pr, g, n, "0") for pr, g, n in base]
    S = [use(pr, g, n, "k", [f"ih{'.2' * i}{'.1' if i < len(base) - 1 else ''}" for i in range(len(base))]) for pr, g, n in step]
    # the claim itself is stated with one common 1/N
    Ns = sorted(n for n, u in inv.items() if u)
    head = f"{{𝕂 : Type}} [CommRing 𝕂] [Fn 𝕂]" + (f" ({' '.join(seq)} : Nat → 𝕂)" if seq else "") + (f" ({' '.join(fixed)} : 𝕂)" if fixed else "")
    head += "".join(f" (i{n} : 𝕂) (j{n} : ({n} : 𝕂) * i{n} = 1)" for n in Ns)
    text = lambda at: " ∧ ".join(f"({put(re.sub('iN', f'i{pr.N}', pr.statement), at)})" for pr, _, _ in base)
    pack = lambda xs: xs[0] if len(xs) == 1 else "⟨" + ", ".join(xs) + "⟩"
    conv = ""
    return (f"theorem t{k} {head}" + "".join(f"\n    ({n} : {s})" for s, n in hyp.items()) +
            f" :\n    ∀ k : Nat, {text('k')} := by\n  intro k\n  induction k with\n  | zero => exact {pack(B)}\n  | succ k ih => exact {pack(S)}\n")


def order(T, sizes): return sorted(range(len(T)), key=lambda i: (T[i].kind == "ns", sizes[i], i))


HEAD = """import Basic
set_option linter.unusedVariables false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace Known
open Lean.Grind Fn

"""


def main(T, out, parts=32):
    os.makedirs(out, exist_ok=True)
    here = os.path.dirname(os.path.abspath(__file__))
    open(os.path.join(out, "Basic.lean"), "w").write(open(os.path.join(here, "Basic.lean")).read())
    files = {}
    for part in range(parts):
        ring, text, names = Ring(), [], []
        for k in range(part, len(T), parts):
            s, n, _ = export(T[k], k + 1, ring)
            text.append(s)
            names += n
        body = HEAD + "\n".join(ring.out) + "\n\n" + "\n".join(text) + "\n" + "\n".join(f"#print axioms {n}" for n in names) + "\nend Known\n"
        body = re.sub(r"\^ (\d+)", r"^ (\1 : Nat)", body)      # telling Lean the type of exponents makes it 15 times faster
        files[f"Part{part + 1}.lean"] = names
        open(os.path.join(out, f"Part{part + 1}.lean"), "w").write(body)
    return files


def lean(out, name, *flags):
    t0 = time.time()
    r = subprocess.run([LEAN, *flags, name], cwd=out, env={**os.environ, "LEAN_PATH": out}, capture_output=True, text=True)
    log = r.stdout + r.stderr
    open(os.path.join(out, name + ".log"), "w").write(log)
    return dict(file=name, code=r.returncode, errors=len(re.findall("error", log)), seconds=round(time.time() - t0), log=log)


STANDARD = {"propext", "Quot.sound", "Classical.choice"}


if __name__ == "__main__":
    out = os.environ.get("OUT", "/tmp/known_lean")
    files = main(load(trace=True), out)
    assert lean(out, "Basic.lean", "-o", "Basic.olean")["code"] == 0
    good, total = 0, sum(map(len, files.values()))
    with ThreadPoolExecutor(4) as ex:
        for r in ex.map(lambda f: lean(out, f), files):
            log = " ".join(r["log"].split())
            clean = dict(re.findall(r"'Known\.(\w+)' depends on axioms: \[([^\]]*)\]", log)) | {n: "" for n in re.findall(r"'Known\.(\w+)' does not depend on any axioms", log)}
            ok = [n for n in files[r["file"]] if n in clean and set(clean[n].split(", ")) - {""} <= STANDARD]
            good += len(ok)
            print(r["file"], "exit", r["code"], "errors", r["errors"], f"{r['seconds']} s, {len(ok)}/{len(files[r['file']])} statements accepted", flush=True)
    print(f"{good}/{total} statements accepted by Lean, using only its standard axioms {sorted(STANDARD)}")
