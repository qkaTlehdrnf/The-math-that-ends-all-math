"""Read the hand-written catalog and turn every line into polynomial equations."""
import glob, os, re
from fractions import Fraction

from engine import FUNCTIONS, Prover
from poly import ONE, P, TRACE, ZERO, atom, atoms, lift, of_atom, var

HERE = os.path.dirname(os.path.abspath(__file__))
f1 = lambda n: lambda p: atom(n, p)


class V:
    """A vector, a matrix row, ... : a tuple of polynomials."""
    def __init__(self, *c): self.c = tuple(map(lift, c))
    def __add__(s, o): return V(*(a + b for a, b in zip(s.c, zero(o, s).c)))
    __radd__ = __add__
    def __neg__(s): return V(*(-a for a in s.c))
    def __sub__(s, o): return s + -zero(o, s)
    def __mul__(s, k): return V(*(a * k for a in s.c))
    __rmul__ = __mul__
    def __truediv__(s, k): return V(*(a / k for a in s.c))
    def parts(s): return list(s.c)


def zero(o, s): return o if isinstance(o, V) else V(*([0] * len(s.c)))


class M:
    def __init__(self, rows): self.r = [list(map(lift, r)) for r in rows]
    def __add__(s, o): return M([[a + b for a, b in zip(p, q)] for p, q in zip(s.r, s.like(o).r)])
    __radd__ = __add__
    def like(s, o): return o if isinstance(o, M) else M([[lift(o) if i == j else 0 for j in range(len(s.r))] for i in range(len(s.r))])
    def __neg__(s): return M([[-a for a in p] for p in s.r])
    def __sub__(s, o): return s + -s.like(o)
    def __rsub__(s, o): return s.like(o) - s
    def __mul__(s, o):
        if isinstance(o, V): return V(*(sum((a * b for a, b in zip(p, o.c)), ZERO) for p in s.r))
        if isinstance(o, M): return M([[sum((p[k] * o.r[k][j] for k in range(len(o.r))), ZERO) for j in range(len(o.r[0]))] for p in s.r])
        return M([[a * o for a in p] for p in s.r])
    def __rmul__(s, o): return M([[a * o for a in p] for p in s.r])
    def __truediv__(s, k): return M([[a / k for a in p] for p in s.r])
    def __pow__(s, n):
        out = s.like(1)
        for _ in range(int(lift(n).const())): out = out * s
        return out
    def parts(s): return [a for p in s.r for a in p]


class C:
    def __init__(self, a, b=0): self.a, self.b = lift(a), lift(b)
    up = staticmethod(lambda o: o if isinstance(o, C) else C(o))
    def __add__(s, o): o = C.up(o); return C(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return C(-s.a, -s.b)
    def __sub__(s, o): return s + -C.up(o)
    def __rsub__(s, o): return C.up(o) - s
    def __mul__(s, o): o = C.up(o); return C(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = C.up(o)
        if not o.b.d: return C(s.a / o.a, s.b / o.a)
        n = o.a * o.a + o.b * o.b
        return C((s.a * o.a + s.b * o.b) / n, (s.b * o.a - s.a * o.b) / n)
    def __rtruediv__(s, o): return C.up(o) / s
    def __pow__(s, n):
        out = C(1)
        for _ in range(int(lift(n).const())): out = out * s
        return out
    def parts(s): return [s.a, s.b]


def dot(u, v): return sum((a * b for a, b in zip(u.c, v.c)), ZERO)
def sq(u): return dot(u, u)
def d2(a, b): return sq(a - b)
def cr(u, v): return u.c[0] * v.c[1] - u.c[1] * v.c[0]
def area2(a, b, c): return cr(b - a, c - a)
def mid(a, b): return (a + b) / 2
def rot(u): return V(-u.c[1], u.c[0])
def cross(u, v):
    a, b, c = u.c; x, y, z = v.c
    return V(b * z - c * y, c * x - a * z, a * y - b * x)
def tri(u, v, w): return dot(u, cross(v, w))
def det(m, *rest):
    r = m.r if isinstance(m, M) else [list(v.c) for v in (m, *rest)]
    if len(r) == 1: return r[0][0]
    return sum(((-1) ** j * r[0][j] * det(M([p[:j] + p[j + 1:] for p in r[1:]])) for j in range(len(r))), ZERO)
def tr(m): return sum((m.r[i][i] for i in range(len(m.r))), ZERO)
def T(m): return M([list(c) for c in zip(*m.r)])
def adj(m):
    n = len(m.r)
    return M([[(-1) ** (i + j) * det(M([[m.r[a][b] for b in range(n) if b != i] for a in range(n) if a != j])) for j in range(n)] for i in range(n)])
def mat(*e):
    n = {1: 1, 4: 2, 9: 3, 16: 4}[len(e)]
    return M([e[i * n:i * n + n] for i in range(n)])
def R2(t): return mat(atom("cos", t), -atom("sin", t), atom("sin", t), atom("cos", t))
def outer(u, v): return M([[a * b for b in v.c] for a in u.c])
def skew(u): a, b, c = u.c; return mat(0, -c, b, c, 0, -a, -b, a, 0)

sin, cos, exp = f1("sin"), f1("cos"), f1("exp")
BASE = {n: f1(n) for n in "sin cos exp log sqrt D Dx Dy Dz Dt Int Ix Iy Iz at0 at1 X0 X1 Y0 Y1 Z0 Z1".split()}
BASE.update({
    "tan": lambda x: sin(x) / cos(x), "cot": lambda x: cos(x) / sin(x), "sec": lambda x: 1 / cos(x), "csc": lambda x: 1 / sin(x),
    "sinh": lambda x: (exp(x) - exp(-x)) / 2, "cosh": lambda x: (exp(x) + exp(-x)) / 2,
    "tanh": lambda x: (exp(x) - exp(-x)) / (exp(x) + exp(-x)),
    "dot": dot, "sq": sq, "d2": d2, "cr": cr, "area2": area2, "mid": mid, "rot": rot, "cross": cross, "tri": tri, "det": det, "tr": tr,
    "T": T, "adj": adj, "mat": mat, "R2": R2, "outer": outer, "skew": skew, "vec": V, "_N": lambda n: lift(Fraction(n)),
})
# vector calculus
d3 = [BASE["Dx"], BASE["Dy"], BASE["Dz"]]
lap = lambda f: sum((d(d(f)) for d in d3), ZERO) if isinstance(f, P) else V(*map(lap, f.c))
lap2 = lambda f: d3[0](d3[0](f)) + d3[1](d3[1](f))
def curl(u):
    a, b, c = u.c; x, y, z = d3
    return V(y(c) - z(b), z(a) - x(c), x(b) - y(a))
def along(u, f): return sum((a * d(f) for a, d in zip(u.c, d3)), ZERO) if isinstance(f, P) else V(*(along(u, g) for g in f.c))
each = lambda d: lambda f: d(f) if isinstance(f, P) else V(*map(d, f.c))
BASE.update({"grad": lambda f: V(*(d(f) for d in d3)), "div": lambda u: sum((d(a) for d, a in zip(d3, u.c)), ZERO), "curl": curl, "lap": lap, "lap2": lap2,
             "along": along, "Dt": each(BASE["Dt"]),
             "box": lambda f: BASE["Iz"](BASE["Iy"](BASE["Ix"](f))), "rect": lambda f: BASE["Iy"](BASE["Ix"](f))})
CAP = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"


def names(kind):
    e = {c: var(c) for c in "abcdefghijklmnopqrstuvwxyz"}
    e["pi"] = var("pi")
    if kind in ("geo2", "geo3"):
        e.update({c: V(*(var(c + k) for k in ("xy" if kind == "geo2" else "xyz"))) for c in CAP})
    elif kind == "cplx":
        e.update({c: C(var(c + "r"), var(c + "i")) for c in "zwuv"})
        e.update({"i": C(0, 1), "conj": lambda z: C(C.up(z).a, -C.up(z).b), "abs2": lambda z: z.a * z.a + z.b * z.b, "Re": lambda z: z.a, "Im": lambda z: z.b,
                  "cis": lambda t: C(cos(t), sin(t)), "cexp": lambda z: C(exp(C.up(z).a) * cos(C.up(z).b), exp(C.up(z).a) * sin(C.up(z).b))})
    elif kind in ("mat2", "mat3"):
        n = int(kind[3])
        e.update({c: M([[var(f"{c}{i}{j}") for j in range(1, n + 1)] for i in range(1, n + 1)]) for c in CAP if c not in "TI"})
        e.update({c: V(*(var(f"{c}{i}") for i in range(1, n + 1))) for c in "uvw"})
        e["I"] = M([[int(i == j) for j in range(n)] for i in range(n)])
    elif kind in ("calc", "vcalc"):
        e.update({c: var(c) for c in "FGHPQRU"})
        if kind == "vcalc":
            e.update({c: V(*(var(c + k) for k in "123")) for c in "FGH"})
            e.update({c + k: var(c + k) for c in "FGH" for k in "123"})
    elif kind == "ns":
        e.update({"U": V(var("u"), var("v"), var("w")), "B": V(var("f"), var("g"), var("h"))})
    return e


def evaluate(s, env):
    s = re.sub(r"(?<![\w.])(\d+)(?![\w.])", r"_N(\1)", s.replace("^", "**"))
    return eval(s, {"__builtins__": {}}, {**BASE, **env})


def parts(x): return x.parts() if hasattr(x, "parts") else [lift(x)]


def equation(s, env):
    """'left = right' or 'expression that is 0' -> list of (left, right)."""
    l, _, r = s.partition("=")
    l, r = evaluate(l.strip(), env), evaluate(r.strip() or "0", env)
    if type(l) is not type(r):
        if isinstance(l, M) or isinstance(r, M):
            l, r = (l, l.like(r)) if isinstance(l, M) else (r.like(l), r)
        elif isinstance(l, C) or isinstance(r, C): l, r = C.up(l), C.up(r)
        elif isinstance(l, V): r = zero(r, l)
    return list(zip(parts(l), parts(r)))


class Theorem:
    """goals: list of (label, left, right, hypotheses) ; ne: things assumed nonzero."""
    def __init__(self, **k): self.__dict__.update(k)


def rules(c, env, k=""):
    """A condition  atom = something  (for every component) that can be used as a formula."""
    out = []
    for i, (l, r) in enumerate(equation(c, env)):
        if len(l.d) != 1 or list(l.d.items())[0][1] != 1 or sum(e for _, e in list(l.d)[0]) != 1: return None
        a = list(l.d)[0][0][0]
        if (l, r) and a not in atoms(r): out.append((f"{k}_{i}", a, r))
        else: return None
    return out


def prover(t, hyps, rewrite):
    return Prover([(n, l - r) for n, l, r in hyps], ne=t.ne, nat=t.kind in ("ind", "sum"), rewrite=rewrite, functions=FUNCTIONS | {"p"} if t.kind == "ns" else FUNCTIONS,
                  fields={"calc": ("D",), "vcalc": ("Dx", "Dy", "Dz"), "ns": ("Dx", "Dy", "Dz", "Dt")}.get(t.kind, ()))


def induction(states, claim, hyps, env):
    """states: 'n=0->n+1, s=0->s+n'. First the claim at the start, then: claim => claim one step later.
    The later values are called n', s', ... and come with the conditions n' = n+1, ..."""
    first, after = [], []
    for t in re.split(r",\s*(?=\w=)", states):
        n, _, r = t.strip().partition("=")
        a, _, b = r.partition("->")
        first.append((f"at_{n}0", ("v", n), evaluate(a, env)))
        after.append((f"at_{n}1", ("v", n + "'"), evaluate(b, env)))
    later = equation(claim, {**env, **{a[1][:-1]: of_atom(a) for _, a, _ in after}})
    now = equation(claim, env)
    ih = [(f"ih{i}", a, b) for i, (a, b) in enumerate(now)]
    return [("처음", l, r, hyps, first) for l, r in now] + [("다음", l, r, hyps + ih, after) for l, r in later]


def load(pattern="*.txt", trace=False):
    TRACE[0] = trace                                # keep the brackets as written (for Lean)
    try:
        return _load(pattern)
    finally:
        TRACE[0] = False


def _load(pattern):
    out = []
    for path in sorted(glob.glob(os.path.join(HERE, "catalog", pattern))):
        area = kind = None
        for ln, line in enumerate(open(path), 1):
            line = line.strip()
            if not line: continue
            if line[0] == "#":
                area, _, kind = (s.strip() for s in line[1:].rpartition("|"))
                continue
            f = [s.strip() for s in line.split(" | ")]
            env = names(kind)
            try:
                name, rest = f[0], f[1:]
                term = formula = None
                if kind == "sum":
                    term, formula = rest[:2]
                    rest = [f"n=0->n+1, s=0->s+({re.sub(r'(?<![a-z])k(?![a-z])', '(n+1)', rest[0])})", f"s = {rest[1]}", *rest[2:]]
                states = rest.pop(0) if kind in ("ind", "sum") else None
                claim, cond = rest[0], rest[1] if len(rest) > 1 else ""
                conds = [c.strip() for c in cond.split(";") if c.strip()]
                hyps, ne, rewrite = [], [], []
                for k, c in enumerate(conds):
                    if "!=" in c: ne += [evaluate(c.split("!=")[0], env)]
                    elif kind in ("calc", "vcalc", "ns") and (eq := rules(c, env, f"h{k}")): rewrite += eq
                    else: hyps += [(f"h{k}_{i}", l, r) for i, (l, r) in enumerate(equation(c, env)) if (l - r).d]
                if states: goals = induction(states, claim, hyps, env)
                else: goals = [("", l, r, hyps, rewrite) for l, r in equation(claim, env)]
                out.append(Theorem(name=name, area=area, kind=kind, states=states, claim=claim, conds=conds, goals=goals, ne=ne, hyps=hyps, rewrite=rewrite, term=term, formula=formula, at=f"{os.path.basename(path)}:{ln}"))
            except Exception as e:
                print("BAD LINE", path.split("/")[-1], ln, line[:90], type(e).__name__, e)
    return out
