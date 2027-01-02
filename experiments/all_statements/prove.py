"""Find a proof and write it as a sum of vectors; check.py adds it up again.

Search (may use any trick, nothing here has to be trusted):
  assume the axioms and that the goal is false; while that is still possible,
  add more uses of the two quantifier rules and facts about numbers.
Result: a tree that asks "is this atom true?" until some used line is false.
Each end of the tree gives one vector; all ends together add up to 1.
"""
from fractions import Fraction
from itertools import count

from pysat.solvers import Solver

from statements import Language, leaves, neg, read, value
from numbers_ import contradiction, merged
from poly import atoms, lift, of_atom, show, var


class Search:
    def __init__(self, axioms, goal, numbers, extra=(), hints=None, limit=4000):
        self.L = Language(numbers)
        self.lines = [("axiom", n, self.L.form(read(a))) for n, a in axioms] + [("goal", "", neg(self.L.form(read(goal))))]
        self.numbers, self.extra, self.limit = numbers, extra, limit
        self.sat, self.ids, self.fresh, self.used, self.size = Solver("cadical153"), {}, count(1), {}, {}
        self.marks, self.born, self.need = [], {}, {}
        self.hints, self.origin = hints or {}, {}
        for l in self.lines:
            self.add(l[2])
            self.note(l[2], l[1] or "goal", 1)

    # ---------- talk to the solver ----------
    def lit(self, e):
        k = e[0]
        if e in self.ids: return self.ids[e]
        v = next(self.fresh)
        self.ids[e] = v
        add = self.sat.add_clause
        if k == "const": add([v if e[1] else -v])
        elif k == "not": a = self.lit(e[1]); add([v, a]); add([-v, -a])
        elif k != "atom":
            a, b = self.lit(e[1]), self.lit(e[2])
            if k == "iff": [add(c) for c in ([-v, -a, b], [-v, a, -b], [v, a, b], [v, -a, -b])]
            else:
                if k == "imp": a = -a
                if k in ("or", "imp"): add([-v, a, b]); add([v, -a]); add([v, -b])
                else: add([v, -a, -b]); add([-v, a]); add([-v, b])
        return v

    def add(self, e):
        m = next(self.fresh)                        # a switch for this line, to find out which lines are needed
        self.sat.add_clause([-m, self.lit(e)])
        self.marks.append(m)

    def line(self, *l):
        if l not in self.used:
            self.used[l] = 1
            self.lines.append(l)
            self.add(l[2])
            if l[0] in ("open", "put"):
                name, level = self.origin[l[1] if l[0] == "open" else l[1][0]]
                self.note(l[2], name, level + 1)
            return True

    # ---------- which things to put in ----------
    def note(self, e, name, level):
        """Remember from which axiom (and how deep inside it) a quantified statement came: hints speak about these."""
        for a in leaves(e):
            if a[0] == "ex": self.origin.setdefault(a, (name, level))

    def things(self, facts):
        out, seen = {}, set()
        def go(p):
            for a in atoms(p):
                if a in seen: continue
                seen.add(a)
                out.setdefault(of_atom(a))
                for q in a[1:] if a[0] != "v" else ():
                    if q.const() is None: out.setdefault(q)
                    go(q)
        def inside(a):
            if a[0] == "P": go(a[1])
            elif a[0] != "b":
                for x in (a[2] if a[0] in ("rel", "f") else a[1:]): inside(x)
        for a in facts:
            if a[0] == "ex": inside(a)
            else:
                for p in (a[2] if a[0] == "rel" else a[1:]): go(p)
        base = list(out)
        for make in self.extra:
            for p in make(base): out.setdefault(p)
        if self.numbers: out.setdefault(lift(0))
        elif not out: out.setdefault(var("something"))
        for p in out: self.born.setdefault(p, len(self.lines))
        return sorted(out, key=lambda p: (self.born[p], weight(p)))

    def cost(self, a, t, have):
        if (a, t) not in self.size: self.size[a, t] = self.calls(leaves(self.L.put(a, t)))
        return len(self.size[a, t] - have)

    def unmet(self, a, t, true):
        """'for all e, if 0 < e then ...' is of use only for an e already known to be positive. Counts what is not known."""
        if (a, t) not in self.need:
            e, out = self.L.put(a, t)[1], []
            while e[0] == "not" and e[1][0] not in ("atom", "const"): e = e[1]
            def go(x, want=True):
                if x[0] == "not": go(x[1], not want)
                elif x[0] == "and" and want: go(x[1]); go(x[2])
                elif x[0] == "atom": out.append((x[1], want))
                elif x[0] == "const" and x[1] != want: out.append((None, want))
            if e[0] in ("imp", "and"): go(e[1])
            self.need[a, t] = out
        return sum(true.get(x) != want for x, want in self.need[a, t])

    def calls(self, facts):
        """All terms f(...) and all products in some facts."""
        out = set()
        def go(p):
            out.update(m for m in p.d if sum(e for _, e in m) > 1)
            for a in atoms(p):
                if a[0] != "v" and a not in out:
                    out.add(a)
                    for q in a[1:]: go(q)
        def inside(a):
            if a[0] == "P": go(a[1])
            elif a[0] != "b":
                for x in (a[2] if a[0] in ("rel", "f") else a[1:]): inside(x)
        for a in facts:
            if a[0] == "ex": inside(a)
            else:
                for p in (a[2] if a[0] == "rel" else a[1:]): go(p)
        return out

    def matter(self, model):
        """A few atoms whose answers in the model already make every line true."""
        out = {}
        truth = lambda e: self.ids[e] in model
        def cost(e): return 0 if e[0] == "const" else int(e[1] not in out) if e[0] == "atom" else sum(map(cost, e[1:]))
        def go(e):
            k = e[0]
            if k == "atom": out[e[1]] = truth(e)
            elif k in ("not", "iff"):
                for x in e[1:]: go(x)
            elif k != "const":
                v = truth(e)
                # and is false / or is true / imp is true: one side is enough
                good = [x for x, want in ((e[1], k == "or"), (e[2], k != "and")) if truth(x) == want]
                if v == (k != "and"): go(min(good, key=cost))
                else: go(e[1]); go(e[2])
        for l in self.lines: go(l[2])
        return out

    def run(self):
        """The needed lines, or None."""
        tried = {}
        for _ in range(3000):
            if not self.sat.solve(assumptions=self.marks): return self.shrink()
            true = self.matter(set(self.sat.get_model()))
            plain = {a: s for a, s in true.items() if a[0] != "ex"}
            bad = (contradiction if self.numbers else merged)(plain)     # facts that cannot be true together
            if bad and self.line("numbers" if self.numbers else "equal", bad[1], clause(bad[0])): continue
            new = sum(bool(self.line("open", a, self.L.open(a))) for a, s in true.items() if a[0] == "ex" and s)
            if new: continue
            pool = self.things(true)
            have = self.calls(true)
            # like puzzle pieces: first the things that make only terms and products we already talk about
            options = []
            for a in [a for a, s in true.items() if a[0] == "ex" and not s]:
                n = tried.setdefault(a, set())
                options += [(self.cost(a, t, have) + self.unmet(a, t, true), i, a, t) for i, t in enumerate(pool)
                            if t not in n and self.hints.get(self.origin[a], lambda t: True)(t)]
            per, options = {}, sorted(options, key=lambda o: o[:2])
            costly = next((o for o in options if o[0]), None)
            for c, i, a, t in [o for o in options if not o[0]] + [costly] * bool(costly):
                per[a] = per.get(a, 0) + 1
                if per[a] <= 4 or c:
                    tried[a].add(t)
                    new += bool(self.line("put", (a, t), self.L.put(a, t)))
            if not new or len(self.lines) > self.limit: return None
        return None

    def shrink(self):
        core = set(self.sat.get_core())
        keep = [i for i, m in enumerate(self.marks) if m in core]
        for i in sorted(keep, key=lambda i: -i):
            if i not in keep: continue
            rest = [j for j in keep if j != i]
            if not self.sat.solve(assumptions=[self.marks[j] for j in rest]):
                core = set(self.sat.get_core())
                keep = [j for j in rest if self.marks[j] in core]
        return [self.lines[i] for i in keep]


def weight(p):
    def w(q): return sum(1 + sum(w(x) for x in a[1:]) if a[0] != "v" else 1 for m in q.d for a, _ in m) + len(q.d)
    return w(p), show(p)


def clause(lits):
    """not (all of these together)"""
    e = None
    for a, sign in lits:
        x = ("atom", a) if sign else ("not", ("atom", a))
        e = x if e is None else ("and", e, x)
    return ("not", e)


def tree(lines, known=None):
    """('end', i): line i is false here. ('ask', atom, if true, if false)."""
    known = known or {}
    vals = [value(l[2], known) for l in lines]
    if False in vals: return ("end", vals.index(False))
    # follow forced answers first: an atom for which one answer ends at once
    open_ = list(dict.fromkeys(a for l, v in zip(lines, vals) if v is None for a in sorted(leaves(l[2]) - set(known), key=repr)))
    best = None
    for a in open_:
        ends = sum(any(value(l[2], {**known, a: s}) is False for l, v in zip(lines, vals) if v is None) for s in (True, False))
        if ends: best = a; break
    if best is None:
        count_ = lambda a: sum(a in leaves(l[2]) for l, v in zip(lines, vals) if v is None)
        best = max(open_, key=count_)
    return ("ask", best, tree(lines, {**known, best: True}), tree(lines, {**known, best: False}))


def prove(axioms, goal, numbers=False, extra=(), hints=None, limit=4000):
    s = Search(axioms, goal, numbers, extra, hints, limit)
    lines = s.run()
    return None if lines is None else (lines, tree(lines))
