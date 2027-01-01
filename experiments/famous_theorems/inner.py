"""Euclidean geometry as an inner-product space, written as equations.

Vectors: constants a, b, p and vector addition `vadd`, negation `vneg`.
Scalars: `+`, `neg`, 0. `dot(u, v)` is the inner product.
Only equations, so the engine of experiment 2 applies unchanged.
"""

def dot(u, v): return ("dot", u, v)
def vadd(u, v): return ("vadd", u, v)
def vneg(u): return ("vneg", u)
def add(p, q): return ("+", p, q)
def neg(p): return ("neg", p)

Z = ("0",)
A, B, P = ("a",), ("b",), ("p",)

AXIOMS = [
    # inner product
    ("D1", dot(vadd("u", "v"), "w"), add(dot("u", "w"), dot("v", "w"))),  # linear, left
    ("D2", dot("u", "v"), dot("v", "u")),                                 # symmetric
    ("D3", dot(vneg("u"), "v"), neg(dot("u", "v"))),                      # negation
    # scalars (commutative group under +)
    ("S1", add(add("x", "y"), "z"), add("x", add("y", "z"))),
    ("S2", add("x", "y"), add("y", "x")),
    ("S3", add("x", Z), "x"),
    ("S4", add("x", neg("x")), Z),
]

# Each problem: name, hypotheses (extra equations about the constants), lhs, rhs.
PROBLEMS = [
    ("Pythagoras: a ⊥ b ⇒ |a+b|² = |a|² + |b|²",
     [("H_perp", dot(A, B), Z)],
     dot(vadd(A, B), vadd(A, B)), add(dot(A, A), dot(B, B))),
    ("Expansion (law of cosines): |a+b|² = |a|² + 2a·b + |b|²",
     [],
     dot(vadd(A, B), vadd(A, B)), add(dot(A, A), add(add(dot(A, B), dot(A, B)), dot(B, B)))),
    ("Thales: |p| = |a| ⇒ (p − a) ⊥ (p + a)",
     [("H_circle", dot(P, P), dot(A, A))],
     dot(vadd(P, vneg(A)), vadd(P, A)), Z),
]

CONSTS = ["0", "a", "b", "p"]
