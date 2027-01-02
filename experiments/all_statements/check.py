"""Check a proof without trusting the search: every line is allowed, and the vectors add up.

Axes here are products of facts, each fact either true (x) or false (~x).
  every question "x?" at a place p gives the vector   p - p*x - p*~x   (x + ~x = 1)
  every end p, where a used line is false, gives      p               (it is a multiple of that line's falsity)
The sum of all of them must be 1 at the empty product and 0 everywhere else.
"""
from statements import Language, neg, read, value
from numbers_ import adds_up, clash
from prove import clause


def check(axioms, goal, numbers, proof):
    lines, t = proof
    L = Language(numbers)
    G, A = L.form(read(goal)), {n: L.form(read(a)) for n, a in axioms}
    for kind, why, e in lines:
        if kind == "axiom": ok = A.get(why) == e
        elif kind == "goal": ok = neg(G) == e
        elif kind == "open": ok = why[0] == "ex" and L.open(why) == e
        elif kind == "put": ok = why[0][0] == "ex" and L.put(*why) == e
        elif kind == "numbers": ok = numbers and clause(facts(e)) == e and adds_up(facts(e), why)
        elif kind == "equal": ok = not numbers and clause(facts(e)) == e and clash(facts(e))
        else: ok = False
        if not ok: return False
    total = {}
    for v in rows(lines, t):
        if v is None: return False
        for m, c in v[1].items(): total[m] = total.get(m, 0) + c
    return {m: c for m, c in total.items() if c} == {frozenset(): 1}


def facts(e):
    """Back from  not(f1 and f2 and ...)  to the list of facts."""
    e, out = e[1], []
    def go(x):
        if x[0] == "and": go(x[1]); go(x[2])
        elif x[0] == "not": out.append((x[1][1], False))
        else: out.append((x[1], True))
    go(e)
    return tuple(out)


def rows(lines, t, place=()):
    """All vectors of the proof: (what, vector)."""
    p = frozenset(place)
    if t[0] == "end":
        yield (t[1], {p: 1}) if value(lines[t[1]][2], dict(place)) is False else None
        return
    a = t[1]
    if a in dict(place): yield None; return
    yield ("ask", a), {p: 1, p | {(a, True)}: -1, p | {(a, False)}: -1}
    yield from rows(lines, t[2], (*place, (a, True)))
    yield from rows(lines, t[3], (*place, (a, False)))
