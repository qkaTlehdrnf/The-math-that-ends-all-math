"""Try the conditions on four ways of writing statements. Written by AI agents.

godel : the classic number, 2^a * 3^b * 5^c * ... for the symbols in order
tree  : tensor with a 1 at (place in the tree, symbol), names of bound variables written out (experiments 4 and 7)
sum   : one exact fraction per product of things (experiment 8); only equalities
new   : statements.py
"""
import json, random
from itertools import islice
from check import check, rows
from combine import combine
from prove import prove
from statements import Language, Reader, TOKEN, code, instance, leaves, neg, plus, read, times, vector, witness
from text import Writer
from theorems import ABS, T

SYMBOLS = {}
L = Language(False)


def primes():
    n, found = 2, []
    while True:
        if all(n % p for p in found): found.append(n); yield n
        n += 1


def godel(s):
    n = 1
    for p, t in zip(primes(), TOKEN.findall(s)): n *= p ** SYMBOLS.setdefault(t, len(SYMBOLS) + 1)
    return n


def ungodel(n):
    back, out = {v: k for k, v in SYMBOLS.items()}, []
    for p in primes():
        if n == 1: return " ".join(out)
        e = 0
        while n % p == 0: n //= p; e += 1
        out.append(back[e])


class Named(Reader):
    """The same reader, but bound variables keep their names."""
    def unary(self, env):
        if self.peek() not in ("all", "ex"): return super().unary(env)
        q, names = self.take(), []
        while self.peek() != ".": names.append(self.take())
        self.take(".")
        body = self.formula(env)
        for x in reversed(names): body = (q, ("f", x, ()), body)
        return body


def tree(s):
    out = set()
    def go(a, at):
        k = a[0]
        if k == "P": out.add((at, str(a[1]))); return
        name, parts = (a[1], a[2]) if k in ("f", "rel") else (k, a[1:])
        out.add((at, name))
        for i, x in enumerate(parts): go(x, at + (i,))
    go(Named(s).formula(), ())
    return frozenset(out)


def new(s, numbers=False): return vector(Language(numbers).form(read(s)))
def whole(s, numbers=False): return vector(Language(numbers).full(read(s)))


def formula_of(v):
    """Read a statement back from its vector: list the cases in which it is true."""
    facts = sorted({a for m in v for a in m}, key=repr)
    out = ("const", False)
    for n in range(2 ** len(facts)):
        yes = {a for i, a in enumerate(facts) if n >> i & 1}
        if sum(c for m, c in v.items() if m <= yes):
            case = ("const", True)
            for a in facts: case = ("and", case, ("atom", a) if a in yes else ("not", ("atom", a)))
            out = ("or", out, case)
    return out


def same(f, a, b): return f(a) == f(b)


def every_statement():
    for _, ax, g, o in T:
        for s in [*[x for _, x in ax], g]: yield s, bool(o.get("numbers"))


R = {}
def say(name, **k): R[name] = k; print(name, k)


# 1. nothing is lost
every = list(every_statement())
say("read back", godel=all(ungodel(godel(s)).split() == TOKEN.findall(s) for s, _ in every),
    new_tree=all(read(Writer().tree(read(s), ())) == read(s) for s, _ in every),
    new_vector=all(new(s, n) == vector(formula_of(new(s, n))) for s, n in every), statements=len(every))

# 2. writings that should not matter
pairs = {
    "names of bound variables": ("all x. ex y. likes(x,y)", "all a. ex b. likes(a,b)"),
    "order of and": ("p(c) & q(c)", "q(c) & p(c)"),
    "not not": ("~~p(c)", "p(c)"),
    "if, turned around": ("p(c) -> q(c)", "~q(c) -> ~p(c)"),
    "x + y and y + x": ("r(a+b)", "r(b+a)"),
    "not all, some not": ("~(all x. p(x))", "ex x. ~p(x)"),
    "order of and, inside all": ("all x. p(x) & q(x)", "all x. q(x) & p(x)"),
    "x + y and y + x, inside all": ("all x y. r(x+y)", "all x y. r(y+x)"),
}
for k, (a, b) in pairs.items(): say("same: " + k, godel=same(godel, a, b), tree=same(tree, a, b), new=same(new, a, b))
say("same meaning, but needs a proof (order of 'all x y')", new=same(new, "all x y. likes(x,y)", "all y x. likes(x,y)"))
say("different statements stay different", new=new("all x. ex y. likes(x,y)") != new("ex y. all x. likes(x,y)"))

# 3. putting a thing in for a variable: 'all x. ex y. x != y' with the thing y put in for x
inside = read("all x. ex y. x != y")[1]
say("substitution", text_replace="ex y. x != y".replace("x ", "y ") + "  (wrong: now about one thing)", new=Writer().tree(instance(inside, read("p(y)")[2][0][1])))

# 4. and / or / not are calculations on the vectors
a, b = "ex x. p(x)", "all x. q(x) -> p(c)"
va, vb = new(a), new(b)
say("calculation", and_=new(f"({a}) & ({b})") == times(va, vb), not_=new(f"~({a})") == plus({frozenset(): 1}, va, -1),
    or_=new(f"({a}) | ({b})") == plus(plus(va, vb), times(va, vb), -1))

# 5. new symbols change nothing that was there
before = {s: new(s, n) for s, n in every}
for s in ("brandnew(c)", "all x. brandnew(x) -> other(x, h(x))"): new(s)
say("new symbols", old_vectors_unchanged=all(new(s, n) == before[s] for s, n in every))

# 6. size
chain = lambda n, o: f" {o} ".join(f"p{i}(c)" for i in range(n))
say("size", godel_digits=len(str(godel(T[-2][2]))), symbols=len(TOKEN.findall(T[-2][2])), tree_ones=len(tree(T[-2][2])), new_atoms=len(new(T[-2][2], True)),
    largest_statement=max(len(new(s, n)) for s, n in every), or_chain={n: len(new(chain(n, "|"))) for n in (2, 5, 10)}, and_chain={n: len(new(chain(n, "&"))) for n in (2, 5, 10)})
say("size without quantifiers", kept_as_one_axis=max(len(new(s, n)) for s, n in every),
    longest_name_when_all_removed=max(len(repr(x)) for s, n in every for x in leaves(Language(n).full(read(s)))), longest_text=max(len(s) for s, _ in every))

# 7. a proved theorem goes into another proof as it is
proof = {n: prove(T[n][1], T[n][2], **T[n][3]) for n in (22, 25, 26, 30, 31)}
for n, parts in ((30, [("삼각부등식", 22), ("두 양수보다 크지 않은 양수가 있다", 25)]), (31, [("삼각부등식", 22), ("두 수보다 작지 않은 수가 있다", 26)])):
    q, ax = proof[n], list(T[n][1])
    size = [len(list(rows(*q)))]
    for name, m in parts:
        q = combine(q, name, proof[m])
        ax = [x for x in ax if x[0] != name] + [x for x in T[m][1] if x not in ax]
        size.append(len(list(rows(*q))))
    say("combined: " + T[n][0], ok=check(ax, T[n][2], True, q), vectors=size, left=[x for x, _ in ax], spoiled=check(ax[1:], T[n][2], True, q))

# 8. spoiled proofs are refused
random.seed(1)
tried = refused = 0
for n in (*range(27), 30, 31):
    _, ax, g, o = T[n]
    num = bool(o.get("numbers"))
    lines, t = proof.get(n) or prove(ax, g, **o)
    used = {w for w, _ in rows(lines, t) if isinstance(w, int)}
    for i in sorted(used):                          # a line that the proof uses is swapped for its opposite
        bad = [*lines]; k, w, e = bad[i]; bad[i] = (k, w, neg(e))
        tried += 1; refused += not check(ax, g, num, (bad, t))
    if t[2] != t[3]:                                # one answer is used for both cases
        tried += 1; refused += not check(ax, g, num, (lines, ("ask", t[1], t[2], t[2])))
say("spoiled proofs", tried=tried, refused=refused)
json.dump(R, open("conditions.json", "w"), ensure_ascii=False, indent=1, default=str)
