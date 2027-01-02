"""Draw the test cases of round 1 from a list of textbook theorems.

    python3 cases/round1/draw_test.py          # rewrites test.json
    python3 cases/round1/draw_test.py --pool   # check the whole list instead

The list and the number per topic were written down before the one draw.
The draw is random; its seed is the two commits that froze rules and method.
Made by the Claude agent of the cases department (사례부).
"""
import json
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from load import problem, read  # noqa: E402

RULES = "271f13b"
METHOD = "12ad6ef98a269f632325b33ef9e766cade8c207a"
TAKE = {"직각의 기본": 3, "피타고라스와 길이": 3, "사각형": 3, "삼각형": 3, "원": 2, "공간": 2, "틀린 문장": 4}

a, b, p, Z = ["a"], ["b"], ["p"], ["0"]
def dot(u, v): return ["dot", u, v]
def V(u, *vs): return V(["vadd", u, vs[0]], *vs[1:]) if vs else u
def S(x, *ys): return S(["+", x, ys[0]], *ys[1:]) if ys else x
def n(u): return ["vneg", u]
def m(u, v): return V(u, n(v))
def sq(u): return dot(u, u)
def tw(x): return S(x, x)


BOOK = "널리 알려진 교과서 벡터 기하"
# topic: (name, sentence, symbols, source, conditions, left, right[, counterexample])
POOL = {
"직각의 기본": [
 ("반대 방향과도 수직", "a와 b가 수직이면, a는 b를 거꾸로 뒤집은 −b와도 수직이다.",
  "a·b = 0 ⇒ a·(−b) = 0", BOOK, [(dot(a, b), Z)], dot(a, n(b)), Z),
 ("삼수선의 정리", "평면 밖의 점 P에서 평면에 내린 수선의 발을 O, 평면 안의 직선 위의 점을 H라 하자. PH가 그 직선에 수직이면 OH도 그 직선에 수직이다. (O가 출발점, P는 p, H는 a, 직선의 방향은 b)",
  "p·b = 0, (p−a)·b = 0 ⇒ a·b = 0", "고등학교 기하 교과서의 삼수선의 정리", [(dot(p, b), Z), (dot(m(p, a), b), Z)], dot(a, b), Z),
 ("내적이 같으면 차와 수직", "p와 a의 내적이 p와 b의 내적과 같으면, p는 a−b와 수직이다.",
  "p·a = p·b ⇒ p·(a−b) = 0", BOOK, [(dot(p, a), dot(p, b))], dot(p, m(a, b)), Z),
 ("둘 다 뒤집어도 내적은 같다", "두 화살표를 모두 거꾸로 뒤집어도 내적은 그대로이다.",
  "(−a)·(−b) = a·b", BOOK, [], dot(n(a), n(b)), dot(a, b)),
 ("평면의 두 방향에 수직이면 섞은 방향에도 수직", "p가 a와 b에 모두 수직이면, a를 두 번, b를 한 번 이은 화살표와도 수직이다.",
  "p·a = 0, p·b = 0 ⇒ p·((a+a)+b) = 0", "유클리드 『원론』 11권 명제 4의 벡터 꼴", [(dot(p, a), Z), (dot(p, b), Z)], dot(p, V(a, a, b)), Z)],
"피타고라스와 길이": [
 ("직각 꼭짓점이 a인 피타고라스", "출발점, a, b를 꼭짓점으로 하는 삼각형에서 a의 각이 직각이면, b의 길이 제곱은 a의 길이 제곱과 b−a의 길이 제곱의 합이다.",
  "a·(b−a) = 0 ⇒ |b|² = |a|² + |b−a|²", "유클리드 『원론』 1권 명제 47", [(dot(a, m(b, a)), Z)], sq(b), S(sq(a), sq(m(b, a)))),
 ("합과 차의 곱", "a+b와 a−b의 내적에 b의 길이 제곱을 더하면 a의 길이 제곱이다.",
  "(a+b)·(a−b) + |b|² = |a|²", "유클리드 『원론』 2권 명제 5의 벡터 꼴", [], S(dot(V(a, b), m(a, b)), sq(b)), sq(a)),
 ("극화 항등식", "두 대각선의 길이 제곱의 차는 a·b의 네 배이다.",
  "|a+b|² = |a−b|² + ((a·b + a·b) + (a·b + a·b))", "선형대수 교과서의 극화 항등식", [], sq(V(a, b)), S(sq(m(a, b)), tw(tw(dot(a, b))))),
 ("수선의 발에서 잰 두 빗변", "p에서 직선에 내린 수선의 발이 출발점이고 a, b가 그 직선 위에 있으면, 두 빗변의 길이 제곱의 차는 밑변의 길이 제곱의 차와 같다.",
  "p·a = 0, p·b = 0 ⇒ |p−a|² + |b|² = |p−b|² + |a|²", BOOK, [(dot(p, a), Z), (dot(p, b), Z)], S(sq(m(p, a)), sq(b)), S(sq(m(p, b)), sq(a))),
 ("거리는 어느 쪽에서 재도 같다", "a에서 b까지의 거리와 b에서 a까지의 거리는 같다.",
  "|a−b|² = |b−a|²", BOOK, [], sq(m(a, b)), sq(m(b, a)))],
"사각형": [
 ("대각선의 길이가 같은 평행사변형은 직사각형", "평행사변형의 두 대각선 a+b와 a−b의 길이가 같으면 두 변은 수직이다. (나눗셈이 없어 결론을 a·b의 네 배가 0이라고 적는다.)",
  "|a+b|² = |a−b|² ⇒ (a·b + a·b) + (a·b + a·b) = 0", "중학교 교과서의 평행사변형 성질", [(sq(V(a, b)), sq(m(a, b)))], tw(tw(dot(a, b))), Z),
 ("영국 국기 정리", "꼭짓점이 출발점, a, a+b, b인 직사각형과 점 p가 있으면, p에서 마주 보는 두 꼭짓점까지의 거리 제곱의 합은 나머지 두 꼭짓점까지의 거리 제곱의 합과 같다.",
  "a·b = 0 ⇒ |p|² + |p−(a+b)|² = |p−a|² + |p−b|²", "영국 국기 정리(British flag theorem)", [(dot(a, b), Z)], S(sq(p), sq(m(p, V(a, b)))), S(sq(m(p, a)), sq(m(p, b)))),
 ("연꼴의 두 대각선은 수직", "출발점, a, p, b를 차례로 이은 사각형에서 이웃한 두 변끼리 길이가 같으면, 두 대각선 p와 a−b는 수직이다. (결론은 두 배가 0이라고 적는다.)",
  "|a|² = |b|², |p−a|² = |p−b|² ⇒ p·(a−b) + p·(a−b) = 0", "중학교 교과서의 연꼴 성질", [(sq(a), sq(b)), (sq(m(p, a)), sq(m(p, b)))], tw(dot(p, m(a, b))), Z),
 ("대각선이 수직인 사각형", "출발점, a, p, b를 차례로 이은 사각형의 두 대각선이 수직이면, 마주 보는 변의 길이 제곱의 합이 서로 같다.",
  "p·(a−b) = 0 ⇒ |a|² + |p−b|² = |p−a|² + |b|²", "중학교 교과서의 피타고라스 정리 활용", [(dot(p, m(a, b)), Z)], S(sq(a), sq(m(p, b))), S(sq(m(p, a)), sq(b))),
 ("정사각형의 대각선", "a와 b가 길이가 같고 수직이면, 대각선 a+b의 길이 제곱은 한 변의 길이 제곱의 두 배이다.",
  "|a|² = |b|², a·b = 0 ⇒ |a+b|² = |a|² + |a|²", "플라톤 『메논』의 정사각형 문제", [(sq(a), sq(b)), (dot(a, b), Z)], sq(V(a, b)), tw(sq(a)))],
"삼각형": [
 ("세 변의 수직이등분선은 한 점에서 만난다", "꼭짓점이 출발점, a, b인 삼각형에서 두 변의 수직이등분선이 p에서 만나면, 나머지 변 a−b의 수직이등분선도 p를 지난다. (나눗셈이 없어 모두 두 배로 적는다.)",
  "((p+p)−a)·a = 0, ((p+p)−b)·b = 0 ⇒ ((p+p)−(a+b))·(a−b) = 0", "외심 정리. 유클리드 『원론』 4권 명제 5", [(dot(m(V(p, p), a), a), Z), (dot(m(V(p, p), b), b), Z)], dot(m(V(p, p), V(a, b)), m(a, b)), Z),
 ("제일 코사인 법칙", "삼각형의 한 변 a−b의 길이 제곱은, 나머지 두 변을 그 변에 비춘 몫을 더한 것과 같다.",
  "|a−b|² = a·(a−b) + b·(b−a)", "고등학교 교과서의 제일 코사인 법칙", [], sq(m(a, b)), S(dot(a, m(a, b)), dot(b, m(b, a)))),
 ("정삼각형의 내적", "출발점, a, b가 정삼각형을 이루면, a·b의 두 배는 한 변의 길이 제곱이다.",
  "|a|² = |b|², |a−b|² = |b|² ⇒ a·b + a·b = |b|²", BOOK, [(sq(a), sq(b)), (sq(m(a, b)), sq(b))], tw(dot(a, b)), sq(b)),
 ("직각삼각형의 두 중선", "직각을 낀 두 변이 a, b이면, 두 변에 그은 중선의 길이 제곱의 합의 네 배는 빗변의 길이 제곱의 다섯 배이다.",
  "a·b = 0 ⇒ |(b+b)−a|² + |(a+a)−b|² = (((|a−b|² + |a−b|²) + |a−b|²) + |a−b|²) + |a−b|²", "교과서와 경시 문제에 자주 나오는 정리", [(dot(a, b), Z)], S(sq(m(V(b, b), a)), sq(m(V(a, a), b))), S(*[sq(m(a, b))] * 5)),
 ("수심의 항등식", "어떤 세 점 a, b, p에서든, 각 점과 나머지 두 점의 차를 내적해 차례로 더하면 0이다.",
  "(a·(b−p) + b·(p−a)) + p·(a−b) = 0", "수심 정리에 쓰이는 오일러의 네 점 항등식", [], S(dot(a, m(b, p)), dot(b, m(p, a)), dot(p, m(a, b))), Z)],
"원": [
 ("밖의 한 점에서 그은 두 접선의 길이는 같다", "중심이 출발점인 원의 밖에 있는 p에서 그은 두 접선이 a, b에서 닿으면, p에서 두 점까지의 거리가 같다.",
  "|a|² = |b|², a·(p−a) = 0, b·(p−b) = 0 ⇒ |p−a|² = |p−b|²", "중학교 교과서의 접선의 길이", [(sq(a), sq(b)), (dot(a, m(p, a)), Z), (dot(b, m(p, b)), Z)], sq(m(p, a)), sq(m(p, b))),
 ("접선과 할선의 정리 (지름을 지날 때)", "p에서 그은 접선이 원과 b에서 닿고, p를 지나는 직선이 지름의 두 끝 a와 −a에서 원과 만나면, 접선의 길이 제곱은 p에서 두 끝으로 가는 두 화살표의 내적과 같다.",
  "|a|² = |b|², b·(p−b) = 0 ⇒ |p−b|² = (p−a)·(p+a)", "유클리드 『원론』 3권 명제 36", [(sq(a), sq(b)), (dot(b, m(p, b)), Z)], sq(m(p, b)), dot(m(p, a), V(p, a))),
 ("직각인 점은 지름의 원 위에 있다", "p에서 출발점과 a를 본 각이 직각이면, p는 출발점과 a를 지름의 두 끝으로 하는 원 위에 있다. (나눗셈이 없어 두 배로 적는다.)",
  "p·(p−a) = 0 ⇒ |(p+p)−a|² = |a|²", "탈레스 정리의 역", [(dot(p, m(p, a)), Z)], sq(m(V(p, p), a)), sq(a)),
 ("길이가 같은 현은 중심각이 같다", "중심이 출발점인 원 위의 a, b, p에서 현 a−b와 b−p의 길이가 같으면, a와 b가 이루는 각과 b와 p가 이루는 각이 같다. (각 대신 내적의 두 배로 적는다.)",
  "|a|² = |p|², |a−b|² = |b−p|² ⇒ a·b + a·b = b·p + b·p", "유클리드 『원론』 3권 명제 27~29", [(sq(a), sq(p)), (sq(m(a, b)), sq(m(b, p)))], tw(dot(a, b)), tw(dot(b, p)))],
"공간": [
 ("세 화살표의 합의 제곱", "세 화살표의 합의 길이 제곱은 각 길이 제곱의 합에 둘씩 짝지은 내적의 두 배를 더한 것이다.",
  "|(a+b)+p|² = ((|a|² + |b|²) + |p|²) + (((a·b + b·p) + p·a) + ((a·b + b·p) + p·a))", BOOK, [], sq(V(a, b, p)), S(S(sq(a), sq(b), sq(p)), tw(S(dot(a, b), dot(b, p), dot(p, a))))),
 ("흘라브카 항등식", "세 화살표를 둘씩 더한 것의 길이 제곱의 합은, 각 길이 제곱의 합에 셋을 모두 더한 것의 길이 제곱을 더한 것이다.",
  "(|a+b|² + |b+p|²) + |p+a|² = ((|a|² + |b|²) + |p|²) + |(a+b)+p|²", "흘라브카(Hlawka) 항등식", [], S(sq(V(a, b)), sq(V(b, p)), sq(V(p, a))), S(sq(a), sq(b), sq(p), sq(V(a, b, p)))),
 ("기둥의 마주 보는 두 대각선", "p가 밑면의 두 변 a, b에 모두 수직이면, 대각선 (a+b)+p와 (a+b)−p의 길이가 같다.",
  "p·a = 0, p·b = 0 ⇒ |(a+b)+p|² = |(a+b)−p|²", BOOK, [(dot(p, a), Z), (dot(p, b), Z)], sq(V(a, b, p)), sq(m(V(a, b), p))),
 ("상자의 면 대각선과 공간 대각선", "a, b, p가 서로 모두 수직이면, 세 면의 대각선의 길이 제곱의 합은 공간 대각선의 길이 제곱의 두 배이다.",
  "a·b = 0, b·p = 0, a·p = 0 ⇒ (|a+b|² + |b+p|²) + |p+a|² = |(a+b)+p|² + |(a+b)+p|²", BOOK, [(dot(a, b), Z), (dot(b, p), Z), (dot(a, p), Z)], S(sq(V(a, b)), sq(V(b, p)), sq(V(p, a))), tw(sq(V(a, b, p))))],
"틀린 문장": [
 ("내적을 약분하기", "p와 a의 내적이 p와 b의 내적과 같으면, a와 b의 길이가 같다.",
  "p·a = p·b ⇒ |a|² = |b|²", "내적을 수의 곱처럼 약분하는 흔한 실수", [(dot(p, a), dot(p, b))], sq(a), sq(b), ([1, 0], [1, 1], [1, 0])),
 ("부호가 틀린 코사인 법칙", "a+b의 길이 제곱에 a·b의 두 배를 더하면 두 변의 길이 제곱의 합이다.",
  "|a+b|² + (a·b + a·b) = |a|² + |b|²", "코사인 법칙의 부호를 틀린 흔한 실수", [], S(sq(V(a, b)), tw(dot(a, b))), S(sq(a), sq(b)), ([1, 0], [1, 0], [0, 0])),
 ("차의 길이를 길이의 차로 셈하기", "a−b의 길이 제곱에 b의 길이 제곱을 더하면 a의 길이 제곱이다.",
  "|a−b|² + |b|² = |a|²", "차의 제곱을 제곱의 차로 바꾸는 흔한 실수", [], S(sq(m(a, b)), sq(b)), sq(a), ([1, 0], [0, 1], [0, 0])),
 ("대각선의 길이가 같으면 마름모", "평행사변형의 두 대각선의 길이가 같으면, 두 변의 길이가 같다.",
  "|a+b|² = |a−b|² ⇒ |a|² = |b|²", "직사각형과 마름모의 조건을 뒤섞은 흔한 실수", [(sq(V(a, b)), sq(m(a, b)))], sq(a), sq(b), ([1, 0], [0, 2], [0, 0])),
 ("마름모는 정사각형", "두 변 a와 b의 길이가 같으면, 두 변은 수직이다.",
  "|a|² = |b|² ⇒ a·b = 0", "마름모와 정사각형을 뒤섞은 흔한 실수", [(sq(a), sq(b))], dot(a, b), Z, ([1, 0], [1, 0], [0, 0])),
 ("직각이 하나 빠진 상자의 대각선", "a와 b가 수직이고 b와 p가 수직이면, a+b+p의 길이 제곱은 세 변의 길이 제곱의 합이다.",
  "a·b = 0, b·p = 0 ⇒ |(a+b)+p|² = (|a|² + |b|²) + |p|²", "상자의 대각선 정리에서 조건 하나를 뺀 문장", [(dot(a, b), Z), (dot(b, p), Z)], sq(V(a, b, p)), S(sq(a), sq(b), sq(p)), ([1, 0], [0, 1], [1, 0])),
 ("두 배를 빠뜨린 평행사변형 법칙", "두 대각선의 길이 제곱의 합은 이웃한 두 변의 길이 제곱의 합이다.",
  "|a+b|² + |a−b|² = |a|² + |b|²", "평행사변형 법칙에서 두 배를 빠뜨린 문장", [], S(sq(V(a, b)), sq(m(a, b))), S(sq(a), sq(b)), ([1, 0], [0, 1], [0, 0])),
 ("모든 평행사변형의 영국 국기 정리", "어떤 평행사변형이든, p에서 마주 보는 두 꼭짓점까지의 거리 제곱의 합은 나머지 두 꼭짓점까지의 거리 제곱의 합과 같다.",
  "|p|² + |p−(a+b)|² = |p−a|² + |p−b|²", "영국 국기 정리에서 직각 조건을 뺀 문장", [], S(sq(p), sq(m(p, V(a, b)))), S(sq(m(p, a)), sq(m(p, b))), ([1, 0], [1, 0], [0, 1]))],
}


def record(topic, row):
    name, words, symbols, source, hyps, lhs, rhs, *ce = row
    c = {"name_ko": name, "topic_ko": topic, "statement_ko": words, "symbols": symbols,
         "kind": "false" if ce else "true", "source": source,
         "hyps": [[f"H{i}", l, r] for i, (l, r) in enumerate(hyps, 1)], "lhs": lhs, "rhs": rhs}
    return c | ({"counterexample": dict(zip("abp", ce[0]))} if ce else {})


def size(t):
    return 1 + sum(map(size, t[1:]))


def length(c):
    """Number of symbols in the conditions and the conclusion."""
    return sum(map(size, [c["lhs"], c["rhs"], *(x for h in c["hyps"] for x in h[1:])]))


def draw():
    rng = random.Random(RULES + METHOD)
    got = [record(t, r) for t, k in TAKE.items() for r in rng.sample(POOL[t], k)]
    got.sort(key=length)  # short to long
    return [{"id": f"R1-T{i:02}", **c} for i, c in enumerate(got, 1)]


def check_pool():
    """Every candidate, drawn or not: true/false as said, and new."""
    import numpy as np
    from check_new import PROBLEMS, clashes, whole_numbers
    from check_numeric import check
    others = [*PROBLEMS, *map(problem, read("round1/practice.json"))]
    for t, rows in POOL.items():
        for i, r in enumerate(rows, 1):
            c = {"id": f"{t} {i}", **record(t, r)}
            q = problem(c)
            ok, note = check(c, np.random.default_rng(0))
            ok = ok and whole_numbers(q) == (c["kind"] == "true")
            print("ok  " if ok else "FAIL", q[0], "|", note, "|", clashes(q, others) or "new")
            others.append(q)


def dump(cases):
    """One line per field, as in practice.json."""
    def one(c):
        return "  {\n" + ",\n".join(f'    "{k}": {json.dumps(v, ensure_ascii=False)}' for k, v in c.items()) + "\n  }"
    return "[\n" + ",\n".join(map(one, cases)) + "\n]\n"


if __name__ == "__main__":
    if sys.argv[1:] == ["--pool"]:
        check_pool()
    else:
        (HERE / "test.json").write_text(dump(draw()), encoding="utf-8")
