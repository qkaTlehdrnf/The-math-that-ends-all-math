"""Two real axiom systems.

Group theory (one-sided axioms, the classic test for equational provers):
  G1  e * x = x
  G2  i(x) * x = e
  G3  (x * y) * z = x * (y * z)

Peano arithmetic, the equational part (no induction):
  P1  x + 0 = x
  P2  x + s(y) = s(x + y)
  P3  x * 0 = 0
  P4  x * s(y) = (x * y) + x
"""

def m(a, b): return ("*", a, b)
def inv(a): return ("i", a)
def add(a, b): return ("+", a, b)
def S(a): return ("s", a)

E, Z = ("e",), ("0",)

GROUP = [
    ("G1", m(E, "x"), "x"),
    ("G2", m(inv("x"), "x"), E),
    ("G3", m(m("x", "y"), "z"), m("x", m("y", "z"))),
]

PEANO = [
    ("P1", add("x", Z), "x"),
    ("P2", add("x", S("y")), S(add("x", "y"))),
    ("P3", m("x", Z), Z),
    ("P4", m("x", S("y")), add(m("x", "y"), "x")),
]


def num(n):
    t = Z
    for _ in range(n):
        t = S(t)
    return t


# Goals in the order a textbook proves them; each is a true theorem.
GROUP_GOALS = [
    ("left cancel", m(inv("x"), m("x", "y")), "y"),
    ("e*e", m(E, E), E),
    ("i(i(x))*e", m(inv(inv("x")), E), "x"),     # needs the earlier ones
    ("right identity", m("x", E), "x"),
    ("right inverse", m("x", inv("x")), E),
    ("i(e)", inv(E), E),
    ("double inverse", inv(inv("x")), "x"),
]

PEANO_GOALS = [
    ("1+1=2", add(num(1), num(1)), num(2)),
    ("2+2=4", add(num(2), num(2)), num(4)),
    ("x+2", add("x", num(2)), S(S("x"))),
    ("2*2=4", m(num(2), num(2)), num(4)),
    ("x*1", m("x", num(1)), add(Z, "x")),
    ("2*3=6", m(num(2), num(3)), num(6)),
    ("x*2", m("x", num(2)), add(add(Z, "x"), "x")),
]
