"""Theorems with 'for all', 'there is' and <=. Each: name, axioms, goal, options."""
import re

import statements  # sets the path to poly.py
from poly import lift

witness = lambda t: len(t.d) == 1 and str(t).startswith("w[") and str(t).count("w[") == 1
half = lambda ts: [t / 2 for t in ts if witness(t)]
middle = lambda ts: [(s + t) / 2 for s in ts for t in ts if s != t and len(s.d) == len(t.d) == 1]
one_more = lambda ts: [t + 1 for t in ts if len(t.d) == 1]

ABS = [("abs+", "all x. x <= abs(x)"), ("abs-", "all x. -x <= abs(x)"), ("abs=", "all x. abs(x) = x | abs(x) = -x")]
MUL = [("abs*", "all x y. abs(x*y) = abs(x)*abs(y)"), ("mono", "all z. 0 <= z -> all x y. x <= y -> x*z <= y*z")]


def derivative(F, a, l):
    """F (text with {} for its input) has slope l at a: the definition with epsilon and delta."""
    return (f"(all e. 0 < e -> ex d. 0 < d & all h. abs(h) < d -> "
            f"abs(({F.format(f'({a}+h)')}) - ({F.format(a)}) - ({l})*h) <= e*abs(h))")


def limit(s, l): return f"(all e. 0 < e -> ex n. all k. n <= k -> abs({s.format('k')} - ({l})) < e)"


TRIANGLE = "all x y. abs(x+y) <= abs(x) + abs(y)"
SMALLER = "all p. 0 < p -> all q. 0 < q -> ex r. 0 < r & r <= p & r <= q"
BIGGER = "all p q. ex r. p <= r & q <= r"
GROUP = [("assoc", "all x y z. m(m(x,y),z) = m(x,m(y,z))"), ("left1", "all x. m(e,x) = x"), ("inv", "all x. m(i(x),x) = e")]

# Hints for two long proofs: which things are worth putting into which condition (the proof itself is still found and checked).
is_half = lambda t: len(t.d) == 1 and t.key[0][1] == lift(1).const() / 2
def came_from(f):
    """Is t the delta (or n) that the condition on f, and on nothing else, provides?"""
    def test(t):
        a = list(t.d)[0][0][0][0] if len(t.d) == 1 and list(t.d)[0] else ""
        return a.startswith("w[") and set(re.findall(r"\b([fgst])\(", a)) == set(f)
    return test
def about(f): return lambda t: {a[0] for m in t.d for a, _ in m} & set("fgst") == {f}
def hints(one, two, small, f, g):
    return {(one, 1): is_half, (two, 1): is_half, (small, 1): came_from(f), (small, 2): came_from(g), ("삼각부등식", 1): about(f), ("삼각부등식", 2): about(g),
            ("goal", 2): lambda t: came_from("")(t) and str(t).startswith("w[and(")}


T = [
    ("소크라테스는 죽는다", [("1", "all x. man(x) -> mortal(x)"), ("2", "man(socrates)")], "mortal(socrates)", {}),
    ("모두에게 참이면 누군가에게 참이다", [("1", "all x. p(x)")], "ex x. p(x)", {}),
    ("‘모두는 아니다’는 ‘아닌 것이 있다’와 같다", [], "~(all x. p(x)) <-> (ex x. ~p(x))", {}),
    ("‘있지 않다’는 ‘모두 아니다’와 같다", [], "~(ex x. p(x)) <-> (all x. ~p(x))", {}),
    ("‘모든’은 ‘그리고’로 나뉜다", [], "(all x. p(x) & q(x)) <-> (all x. p(x)) & (all x. q(x))", {}),
    ("‘어떤’은 ‘또는’으로 나뉜다", [], "(ex x. p(x) | q(x)) <-> (ex x. p(x)) | (ex x. q(x))", {}),
    ("모두가 좋아하는 하나가 있으면, 누구나 좋아하는 것이 있다", [], "(ex y. all x. likes(x,y)) -> (all x. ex y. likes(x,y))", {}),
    ("술집의 역설", [], "ex x. (drinks(x) -> all y. drinks(y))", {}),
    ("이발사의 역설: 그런 이발사는 없다", [], "~(ex b. all x. shaves(b,x) <-> ~shaves(x,x))", {}),
    ("러셀의 역설: 자기를 담지 않는 집합만 모은 집합은 없다", [], "~(ex r. all x. x in r <-> ~(x in x))", {}),
    ("칸토어 정리의 핵심: 목록에 없는 모임이 늘 있다", [("대각선", "ex d. all x. x in d <-> ~(x in f(x))"), ("1", "all a b. a = b -> (all x. x in a <-> x in b)")], "~(all s. ex x. f(x) = s)", {}),
    ("부분집합은 이어진다", [("정의", "all a b. sub(a,b) <-> (all x. x in a -> x in b)")], "all a b c. sub(a,b) & sub(b,c) -> sub(a,c)", {}),
    ("서로 부분집합이면 같다", [("정의", "all a b. sub(a,b) <-> (all x. x in a -> x in b)"), ("원소가 같으면 같다", "all a b. (all x. x in a <-> x in b) -> a = b")], "all a b. sub(a,b) & sub(b,a) -> a = b", {}),
    ("빈 집합은 모두의 부분집합", [("정의", "all a b. sub(a,b) <-> (all x. x in a -> x in b)"), ("빈 집합", "all x. ~(x in empty)")], "all a. sub(empty,a)", {}),
    ("같음은 거꾸로 써도 이어 써도 된다", [], "all x y z. x = y & z = y -> z = x", {}),
    ("일대일 함수 둘을 이으면 일대일", [("1", "all x y. f(x) = f(y) -> x = y"), ("2", "all x y. g(x) = g(y) -> x = y")], "all x y. g(f(x)) = g(f(y)) -> x = y", {}),
    ("전부 덮는 함수 둘을 이으면 전부 덮는다", [("1", "all y. ex x. f(x) = y"), ("2", "all y. ex x. g(x) = y")], "all y. ex x. g(f(x)) = y", {}),
    ("항등원은 하나뿐", [("1", "all x. m(e,x) = x"), ("2", "all x. m(x,k) = x")], "e = k", {}),
    ("가장 큰 수는 없다", [], "~(ex m. all x. x <= m)", dict(numbers=True, extra=[one_more])),
    ("어떤 수보다도 큰 수가 있다", [], "all x. ex y. x < y", dict(numbers=True, extra=[one_more])),
    ("두 수 사이에 늘 다른 수가 있다", [], "all x y. x < y -> ex z. x < z & z < y", dict(numbers=True, extra=[middle])),
    ("크기는 이어진다", [], "all x y z. x <= y & y < z -> x < z", dict(numbers=True)),
    ("삼각부등식", ABS, TRIANGLE, dict(numbers=True)),
    ("절댓값은 0 이상", ABS, "all x. 0 <= abs(x)", dict(numbers=True)),
    ("모든 양수보다 작은 0 이상의 수는 0뿐", [], "all x. 0 <= x & (all e. 0 < e -> x <= e) -> x = 0", dict(numbers=True, extra=[half])),
    ("두 양수보다 크지 않은 양수가 있다", [], SMALLER, dict(numbers=True)),
    ("두 수보다 작지 않은 수가 있다", [], BIGGER, dict(numbers=True)),
    ("변하지 않는 함수의 미분은 0", ABS + MUL, derivative("c", "a", "0"), dict(numbers=True)),
    ("x의 미분은 1", ABS + MUL, derivative("{}", "a", "1"), dict(numbers=True)),
    ("x²의 미분은 2x", ABS + MUL, derivative("{0}*{0}", "a", "2*a"), dict(numbers=True)),
    ("합의 미분은 미분의 합", [("삼각부등식", TRIANGLE), ("두 양수보다 크지 않은 양수가 있다", SMALLER), ("f의 미분", derivative("f({})", "a", "l")), ("g의 미분", derivative("g({})", "a", "m"))],
     derivative("f({0})+g({0})", "a", "l+m"), dict(numbers=True, extra=[half], hints=hints("f의 미분", "g의 미분", "두 양수보다 크지 않은 양수가 있다", "f", "g"))),
    ("수열의 극한: 합의 극한은 극한의 합", [("삼각부등식", TRIANGLE), ("두 수보다 작지 않은 수가 있다", BIGGER), ("1", limit("s({})", "a")), ("2", limit("t({})", "b"))], limit("(s({0})+t({0}))", "a+b"), dict(numbers=True, extra=[half], hints=hints("1", "2", "두 수보다 작지 않은 수가 있다", "s", "t"))),
]
# false or unprovable statements: the search must not find a proof
WRONG = [
    ("누구나 좋아하는 것이 있으면, 모두가 좋아하는 하나가 있다", [], "(all x. ex y. likes(x,y)) -> (ex y. all x. likes(x,y))", {}),
    ("누군가에게 참이면 모두에게 참이다", [], "(ex x. p(x)) -> (all x. p(x))", {}),
    ("‘어떤’은 ‘그리고’로 모인다", [], "(ex x. p(x)) & (ex x. q(x)) -> (ex x. p(x) & q(x))", {}),
    ("가장 큰 수가 있다", [], "ex m. all x. x <= m", dict(numbers=True, extra=[one_more])),
    ("작거나 같으면 작다", [], "all x y. x <= y -> x < y", dict(numbers=True)),
    ("합의 미분은 첫째 미분과 같다", [("삼각부등식", TRIANGLE), ("두 양수보다 크지 않은 양수가 있다", SMALLER), ("f의 미분", derivative("f({})", "a", "l")), ("g의 미분", derivative("g({})", "a", "m"))],
     derivative("f({0})+g({0})", "a", "l"), dict(numbers=True, extra=[half])),
]
