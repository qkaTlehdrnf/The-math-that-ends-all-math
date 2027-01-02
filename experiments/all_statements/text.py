"""Write trees and forms back as text. Statements without witnesses can be read again by statements.read."""
from fractions import Fraction

INFIX = {"and": "&", "or": "|", "imp": "->", "iff": "<->"}


class Writer:
    """Witness names are long, so in proofs each gets a short name c1, c2, ... and its meaning is listed."""
    def __init__(self): self.names, self.meaning = {}, []

    def poly(self, p):
        out = ""
        for m, c in p.key or (((), Fraction(0)),):
            parts = [self.atom(a) for a, e in m for _ in range(e)]
            size = abs(c)
            body = "*".join(([] if size.numerator == 1 and parts else [str(size.numerator)]) + parts) + (f"/{size.denominator}" if size.denominator != 1 else "")
            out += (" - " if c < 0 else " + ") + body
        return out[3:] if out.startswith(" + ") else "-" + out[3:]

    def atom(self, a):
        name, args = (a[1], ()) if a[0] == "v" else (a[0], a[1:])
        if name.startswith("w["):
            if a not in self.names:
                inside = [self.poly(x) for x in args]
                self.names[a] = f"c{len(self.names) + 1}"
                from statements import WITNESS
                self.meaning.append((self.names[a], self.tree(fill(WITNESS[name], inside), ("x",))))
            return self.names[a]
        return name + ("(" + ", ".join(map(self.poly, args)) + ")" if args else "")

    def tree(self, a, names=()):
        k = a[0]
        t = lambda x: self.tree(x, names)
        if k in ("all", "ex"):
            x = "xyzuv"[len(names)] if len(names) < 5 else f"x{len(names)}"
            return f"({k} {x}. {self.tree(a[1], (x, *names))})"
        if k == "not": return "~" + t(a[1])
        if k in INFIX: return f"({t(a[1])} {INFIX[k]} {t(a[2])})"
        if k == "le": return f"({t(a[1])} <= {t(a[2])})"
        if k == "eq": return f"({t(a[1])} = {t(a[2])})"
        if k == "rel" and a[1] == "in": return f"({t(a[2][0])} in {t(a[2][1])})"
        if k in ("rel", "f"): return a[1] + ("(" + ", ".join(map(t, a[2])) + ")" if a[2] else "")
        if k == "b": return names[a[1]]
        if k == "text": return a[1]
        if k == "P": return "(" + self.poly(a[1]) + ")" if len(a[1].d) > 1 else self.poly(a[1])
        return f"({t(a[1])} {k} {t(a[2])})"

    def fact(self, a):
        if a[0] == "ex": return self.tree(a)
        if a[0] == "le": return f"({self.poly(a[1])} <= 0)"
        if a[0] == "eq": return f"({self.poly(a[1])} = {self.poly(a[2])})"
        return self.tree(("rel", a[1], tuple(("P", p) for p in a[2])))

    def form(self, e):
        k = e[0]
        if k == "const": return "true" if e[1] else "false"
        if k == "atom": return self.fact(e[1])
        if k == "not": return "~" + self.form(e[1])
        return f"({self.form(e[1])} {INFIX[k]} {self.form(e[2])})"


def fill(a, inside):
    if a[0] == "hole": return ("text", "(" + inside[a[1]] + ")" if " " in inside[a[1]] else inside[a[1]])
    if a[0] in ("P", "b"): return a
    if a[0] in ("rel", "f"): return (a[0], a[1], tuple(fill(x, inside) for x in a[2]))
    return (a[0], *(fill(x, inside) for x in a[1:]))
