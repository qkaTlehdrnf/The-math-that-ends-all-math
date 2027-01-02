"""Round 1 rules (made by the Claude agent of the rules department, 규칙부).

RULES  extra equations for the search, usable in both directions:
           sketch_search.search(s, t, RULES + hyps, budget)
       u, v, w stand for vectors and x, y, z for numbers.
SLACK  the searcher drops terms more than SLACK larger than the larger side of
       the goal. It was 6, too small for these equations:
           sketch_search.SLACK = SLACK
LEMMAS steps used only to derive RULES; do not pass them to the search.

Derivations: derivations_round1.json and Round1Rules.lean, made by derive.py.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent
                       / "experiments" / "famous_theorems"))
from inner import Z, add, dot, neg, vadd, vneg  # noqa: E402

SLACK = 16


def sq(t):
    return dot(t, t)


def twice(t):
    return add(t, t)


LEMMAS = [
    ("RIGHT_ADD", dot("u", vadd("v", "w")), add(dot("u", "v"), dot("u", "w"))),
    ("RIGHT_NEG", dot("u", vneg("v")), neg(dot("u", "v"))),
    ("NEG_NEG", neg(neg("x")), "x"),
    ("SUM_NEG", add(add("x", "y"), add(neg("x"), neg("y"))), Z),
    ("NEG_ADD", neg(add("x", "y")), add(neg("x"), neg("y"))),
]

RULES = [
    ("NEG_ZERO", neg(Z), Z),
    ("CANCEL", add("x", add("y", neg("x"))), "y"),
    ("SQ_ADD", sq(vadd("u", "v")),
     add(add(sq("u"), sq("v")), twice(dot("u", "v")))),
    ("SQ_SUB", sq(vadd("u", vneg("v"))),
     add(add(sq("u"), sq("v")), neg(twice(dot("u", "v"))))),
    ("SUM_DIFF", dot(vadd("u", "v"), vadd("u", vneg("v"))),
     add(sq("u"), neg(sq("v")))),
    ("TWICE_DOT", twice(dot("u", "v")),
     add(sq(vadd("u", "v")), neg(add(sq("u"), sq("v"))))),
]
