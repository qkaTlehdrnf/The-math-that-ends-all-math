"""Write polynomials and catalog lines the way people write them.

The result is plain text with  ^{...}  for raised and  _{...}  for lowered
text; proofs.py and the viewer turn these into real super- and subscripts.
"""
import ast, re
from poly import degree

SUP = str.maketrans("0123456789-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁻")
PARTIAL = {"Dx": "∂_{x}", "Dy": "∂_{y}", "Dz": "∂_{z}", "Dt": "∂_{t}"}
VALUE = {"at0": "x=a", "at1": "x=b", "X0": "x=a", "X1": "x=b", "Y0": "y=c", "Y1": "y=d", "Z0": "z=e", "Z1": "z=k"}
INTS = {"Int": "∫_{a}^{b} ", "Ix": "∫_{x} ", "Iy": "∫_{y} ", "Iz": "∫_{z} "}
FUNC = set("fghuvwFGPQRTU")


def name(s):
    if s == "pi": return "π"
    if s.endswith("'"): return name(s[:-1]) + "_{다음}"
    return s if len(s) == 1 else f"{s[0]}_{{{s[1:]}}}"


def raised(s): return s.translate(SUP) if re.fullmatch(r"-?\d+", s) else f"^{{{s}}}"


LETTERS = re.compile(r"\d*([A-Za-zπ](_\{[^{}]*\})?[⁰¹²³⁴⁵⁶⁷⁸⁹]*|(?<![fghuvwFGPQRTU])\([^()]*\)[⁰¹²³⁴⁵⁶⁷⁸⁹]*)*")

NAMES = re.compile(r"(sin|cos|tan|cot|sec|csc|sinh|cosh|tanh|log|det|tr|adj|R|중점|켤레)\(|[가-힣]")


def times(a, b):
    """a times b: 2ab, n(n+1), but 2·sin(x), u·(v+w)."""
    plain = lambda s: LETTERS.fullmatch(s) and not NAMES.search(s)
    return a + b if plain(a) and plain(b) and not b[0].isdigit() and not (b[0] == "(" and a[-1] in FUNC) else f"{a}·{b}"


def product(fs):
    out = fs[0]
    for f in fs[1:]: out = times(out, f)
    return out


def power(s, e, simple):
    if e == "1": return s
    m = re.match(r"(sin|cos|tan|cot|sec|csc|sinh|cosh|tanh|log)(\([^()]*(?:\([^()]*\)[^()]*)*\))$", s)
    if m and re.fullmatch(r"\d+", e): return m[1] + raised(e) + m[2]
    return (s if simple else f"({s})") + raised(e)


def atom(a):
    """(text, may an exponent be put on it directly?)"""
    f = a[0]
    if f == "v": return name(a[1]), True
    p = a[1]
    s = poly(p)
    one = len(p.d) == 1                             # a single term
    var = one and degree(p.key[0][0]) == 1 and p.key[0][1] == 1
    plain = var and list(p.d)[0][0][0][0] == "v"
    nice = plain or re.fullmatch(r".′+", s)
    if f in ("sin", "cos", "log"): return f"{f}({s})", True
    if f == "sqrt": return ("√" + s if re.fullmatch(r"\d|[a-zπ]", s) else f"√({s})"), True
    if f == "exp": return f"e^{{{s}}}", False
    if f == "pw": return power(s, poly(a[2]) if poly(a[2]) != "1" else "(1)", plain or p.const() is not None and p.const() > 0), False
    if f == "D": return (s + "′" if nice else f"({s})′"), True
    if f in PARTIAL: return PARTIAL[f] + (s if var else f"({s})"), False
    if f in VALUE: return (f"{s}(a)" if f == "at0" else f"{s}(b)") if nice and f in ("at0", "at1") and s != "x" else (s if var else f"({s})") + f"|_{{{VALUE[f]}}}", False
    if f in INTS: return INTS[f] + (s if one and "/" not in s and s[0] != "−" else f"({s})") + (" dx" if f == "Int" else ""), False
    if f == "inv": return f"1/{s if plain else '(' + s + ')'}", False
    return f"{f}({', '.join(poly(q) for q in a[1:])})", True


def mono(m, c):
    c = abs(c)
    top, bottom = [], []
    for a, e in m:
        if a[0] == "inv":
            q = a[1]
            plain = len(q.d) == 1 and degree(q.key[0][0]) == 1 and q.key[0][1] == 1
            s, ok = atom(list(q.d)[0][0][0]) if plain else (poly(q), False)
            bottom.append(power(s, str(e), ok) if e > 1 else s if plain else f"({s})")
            bottom.sort(key=lambda b: b[0] == "(")
        else:
            s, ok = atom(a)
            top.append((a[0] != "v", power(s, str(e), ok) if e > 1 else s))
    top = [s for _, s in sorted(top, key=lambda t: t[0])]
    if c.numerator != 1 or not top: top.insert(0, str(c.numerator))
    if c.denominator != 1: bottom.insert(0, str(c.denominator))
    s = product(top)
    if bottom:
        b = product(bottom)
        s += "/" + (b if len(bottom) == 1 else f"({b})")
    return s


def poly(p):
    if not p.d: return "0"
    return terms([(m, c) for m, c in p.key])


def terms(ts):
    out = ""
    for i, (m, c) in enumerate(ts):
        out += ("−" if c < 0 else "") if i == 0 else (" − " if c < 0 else " + ")
        out += mono(m, c)
    return out or "0"


# ---------- catalog lines ----------
class Text:
    """Python expression of the catalog -> (text, strength): 1 sum, 2 product, 3 power, 4 atom."""
    def __init__(self, kind): self.kind = kind

    def line(self, s):
        for op, sign in (("!=", " ≠ "), ("=", " = ")):
            if op in s:
                l, r = s.split(op, 1)
                return self.text(l) + sign + self.text(r)
        return self.text(s) + " = 0"

    def wrap_sum(self, term): return "1부터 n까지 " + self.text(term) + "의 합"

    def text(self, s): return self.go(ast.parse(s.strip().replace("^", "**"), mode="eval").body)[0]

    def wrap(self, n, least):
        s, k = self.go(n)
        return s if k >= least else f"({s})"

    def go(self, n):
        if isinstance(n, ast.Constant): return str(n.value), 4
        if isinstance(n, ast.Name): return name(n.id), 4
        if isinstance(n, ast.UnaryOp): return "−" + self.wrap(n.operand, 2), 1
        if isinstance(n, ast.BinOp):
            o = type(n.op).__name__
            if o == "Add": return f"{self.go(n.left)[0]} + {self.wrap(n.right, 2)}", 1
            if o == "Sub": return f"{self.go(n.left)[0]} − {self.wrap(n.right, 2)}", 1
            if o in ("Mult", "Div") and isinstance(n.left, ast.UnaryOp): return "−" + self.go(ast.BinOp(n.left.operand, n.op, n.right))[0], 1
            if o == "Mult": return times(self.wrap(n.left, 2), self.wrap(n.right, 2.5)), 2
            if o == "Div": return f"{self.wrap(n.left, 2)}/{self.wrap(n.right, 3)}", 2
            s, k = self.go(n.left)
            if s.endswith("′"): k = 3
            return power(s, self.go(n.right)[0], k >= 4), 3
        f, a = n.func.id, n.args
        t = [self.go(x)[0] for x in a]
        w = lambda i: self.wrap(a[i], 4)
        letters = all(isinstance(x, ast.Name) for x in a)
        if f in ("sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "log", "det", "tr", "adj"): return f"{f}({t[0]})", 4
        if f == "sqrt": return ("√" + t[0] if re.fullmatch(r"\d|[a-z]", t[0]) else f"√({t[0]})"), 4
        if f in ("exp", "cexp"): return f"e^{{{t[0]}}}", 3
        if f == "cis": return f"(cos({t[0]}) + i·sin({t[0]}))", 4
        if f == "D": return (t[0] if re.fullmatch(r"[A-Za-z]′*|\(.*\)′", t[0]) else f"({t[0]})") + "′", 4
        if f in PARTIAL: return PARTIAL[f] + self.wrap(a[0], 3.5), 3.5
        if f in VALUE:
            if f in ("at0", "at1") and re.fullmatch(r".′*", t[0]) and t[0] != "x": return f"{t[0]}({'ab'[int(f[2])]})", 4
            return f"{w(0)}|_{{{VALUE[f]}}}", 3.5
        if f == "Int": return f"∫_{{a}}^{{b}} {self.wrap(a[0], 2)} dx", 2.2
        if f in INTS: return INTS[f] + self.wrap(a[0], 2), 2.2
        if f == "rect": return f"∬ {self.wrap(a[0], 2)} dx dy", 2.2
        if f == "box": return f"∭ {self.wrap(a[0], 2)} dx dy dz", 2.2
        if f == "d2": return (f"|{t[0]}{t[1]}|²" if letters else f"|{t[0]} − {self.wrap(a[1], 2)}|²"), 3.8
        if f in ("sq", "abs2"): return f"|{t[0]}|²", 3.8
        if f == "dot": return f"{w(0)} • {w(1)}", 1.5
        if f in ("cr", "cross"): return f"{w(0)} × {w(1)}", 1.5
        if f == "tri": return f"{w(0)} • ({w(1)} × {w(2)})", 1.5
        if f == "area2": return f"2·넓이({', '.join(t)})", 2
        if f == "mid": return f"중점({', '.join(t)})", 4
        if f == "rot": return f"회전90°({t[0]})", 4
        if f == "R2": return f"R({t[0]})", 4
        if f == "conj": return f"켤레({t[0]})", 4
        if f in ("Re", "Im"): return f"{'실수부' if f == 'Re' else '허수부'}({t[0]})", 4
        if f == "T": return f"{w(0)}^{{T}}", 3
        if f == "vec": return f"({', '.join(t)})", 4
        if f == "mat":
            k = {1: 1, 4: 2, 9: 3, 16: 4}[len(t)]
            return "[" + " ; ".join(", ".join(t[i * k:i * k + k]) for i in range(k)) + "]", 4
        if f == "outer": return f"{w(0)} ⊗ {w(1)}", 2.2
        if f == "skew": return f"[{t[0]}]_{{×}}", 4
        if f == "grad": return f"∇{self.wrap(a[0], 4)}", 3.5
        if f == "div": return f"∇ • {w(0)}", 2.2
        if f == "curl": return f"∇ × {w(0)}", 2.2
        if f in ("lap", "lap2"): return f"∇²{self.wrap(a[0], 4)}", 3.5
        if f == "along": return f"({t[0]} • ∇){w(1)}", 3.5
        raise KeyError(f)
