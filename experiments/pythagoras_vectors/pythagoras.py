"""Pythagoras from two formulas, shown with vectors and matrices only.

goal       a·b = 0  =>  |a+b|² = |a|² + |b|²
formula 1  |x+y|² = (|x|² + 2(x·y)) + |y|²
formula 2  (x + 2·0) + y = x + y

python3 pythagoras.py        # prints results.md and writes Pythagoras.lean
"""
import random
import sys
from itertools import product

import numpy as np

from matrices import HERE, Piece, Space, unvec
from terms import positions, replace, subst

sys.path.insert(0, str(HERE.parent / "docking"))
sys.path.insert(0, str(HERE.parent / "famous_theorems"))
from inner import AXIOMS, typed_steps  # noqa: E402

A, B, Z = ("a",), ("b",), ("0",)
def dot(u, v): return ("dot", u, v)
def add(x, y): return ("+", x, y)
def plus(u, v): return ("vadd", u, v)
def two(x): return ("two", x)


F1 = (dot(plus("u", "v"), plus("u", "v")), add(add(dot("u", "u"), two(dot("u", "v"))), dot("v", "v")))
F2 = (add(add("x", two(Z)), "y"), add("x", "y"))
H = (dot(A, B), Z)
LEFT, RIGHT = dot(plus(A, B), plus(A, B)), add(dot(A, A), dot(B, B))
PLAN = [("공식 1", *F1, ()), ("조건 a·b = 0", *H, (1, 2, 1)), ("공식 2", *F2, ())]


def show(t):
    if len(t) == 1:
        return t[0]
    if t[0] == "dot":
        return f"|{show(t[1])}|²" if t[1] == t[2] else f"{show(t[1])}·{show(t[2])}"
    if t[0] == "two":
        return f"2({show(t[1])})"
    l, r = show(t[1]), show(t[2])
    return f"({l}) + {r}" if t[1][0] == "+" else f"{l} + {r}" if t[0] == "+" else f"{l}+{r}"


def countermodel(assume, goal, tries=200000):
    """A tiny world (numbers mod 2 or 3, operations given by tables) where
    `assume` holds everywhere and `goal` fails: then `assume` cannot prove it."""
    rng = random.Random(0)
    for k in range(tries):
        n = 2 + k % 2
        ops = {"dot": {}, "+": {}, "vadd": {}, "two": {}, "0": 0, "a": rng.randrange(n), "b": rng.randrange(n)}
        for i, j in product(range(n), repeat=2):
            for o in ("dot", "+", "vadd"):
                ops[o][i, j] = rng.randrange(n)
            ops["two"][i,] = rng.randrange(n)

        def val(t, env):
            if isinstance(t, str):
                return env[t]
            if len(t) == 1:
                return ops[t[0]]
            return ops[t[0]][tuple(val(x, env) for x in t[1:])]

        def holds(e):
            vs = sorted({u for side in e for _, u in positions(side) if isinstance(u, str)})
            return all(val(e[0], dict(zip(vs, c))) == val(e[1], dict(zip(vs, c)))
                       for c in product(range(n), repeat=len(vs)))
        if all(map(holds, assume)) and not holds(goal):
            return n, k
    return None


def main():
    terms = [LEFT]
    for _, l, r, at in PLAN:
        t = terms[-1]
        sub = dict(positions(t))[at]
        from terms import match
        terms.append(replace(t, at, subst(r, match(l, sub))))
    assert terms[-1] == RIGHT
    sp = Space(terms)
    xs, out = [sp.vector(t) for t in terms], []
    out += ["# 결과 (pythagoras.py가 만든 파일)", "", f"칸 수: {len(sp.axes)} (맨 앞 칸은 늘 1)", "",
            "| 식 | 1인 칸의 수 | 벡터에서 되읽은 식과 같은가 |", "| --- | --- | --- |"]
    for t, x in zip(terms, xs):
        back = unvec([sp.axes[i] for i in np.nonzero(x)[0] if i])
        out.append(f"| `{show(t).replace("|", "‖")}` | {x[1:].sum()} | {'예' if back == t else '아니오'} |")
    out += ["", "## 1. 맞물림: 공식의 왼쪽 벡터와 식 벡터의 내적", "",
            "공식 1은 `|x+y|²`꼴이므로 같은 글자가 들어갈 두 자리가 정말 같은지도 봅니다.", "",
            "| 쓰는 것 | 필요한 기호 수 | 내적 | 같은 글자 자리끼리 같은가 | 맞는가 |", "| --- | --- | --- | --- | --- |"]
    Ms, x = [], xs[0]
    for (name, l, r, at), nxt in zip(PLAN, xs[1:]):
        s = sp.socket(l, at)
        M = sp.step(l, r, at, {})
        keys = {sp.axes[i]: 1 for i in np.nonzero(x)[0] if i}
        full = Piece(name, l, r).fits(keys, at)   # inner product and equal repeated parts
        rep = any(len(v) > 1 for v in Piece(name, l, r).a.values())
        out.append(f"| {name} | {s.sum()} | {s @ x} | {('예' if full else '아니오') if rep else '해당 없음'} | {'예' if full else '아니오'} |")
        assert full
        x = M @ x
        assert (x == nxt).all()
        Ms.append(M)
    P = Ms[2] @ Ms[1] @ Ms[0]
    goal = sp.vector(RIGHT)
    out += ["", "## 2. 충분함: 행렬을 이어 곱한 결과", "",
            f"- 행렬 크기: {P.shape[0]}×{P.shape[1]}, 세 행렬에서 0이 아닌 칸: {[int((M != 0).sum()) for M in Ms]}",
            f"- M(공식 2)·M(조건)·M(공식 1)·(왼쪽 식) 과 (오른쪽 식)이 다른 칸: **{int((P @ xs[0] != goal).sum())}개**"]
    out += ["", "하나를 빼고 곱했을 때:", "", "| 뺀 것 | 다른 칸 | 그 과정에서 맞물림 검사 |", "| --- | --- | --- |"]
    for skip in range(3):
        y, notes = xs[0], []
        for k, M in enumerate(Ms):
            if k != skip:
                name, l, _, at = PLAN[k]
                s = sp.socket(l, at)
                if s @ y != s.sum():
                    notes.append(f"{name}: {s.sum()}개 필요한데 {s @ y}개 (실패)")
                y = M @ y
        out.append(f"| {PLAN[skip][0]} | {int((y != goal).sum())} | {', '.join(notes) or '모두 통과'} |")
    out += ["", "**주의**: 조건을 빼도 곱셈 결과는 목표와 같게 나옵니다. 공식 2의 행렬은 가운데 항이 `2·0`인지 보지 않고 "
            "그 자리를 지우기 때문입니다. 그래서 곱셈 결과만으로는 증명이 아니며, 매 단계 맞물림 검사가 함께 통과해야 합니다."]
    out += ["", "## 3. 셋이 모두 필요함: 하나를 빼면 목표가 틀리는 작은 세계", ""]
    rules = {"공식 1": F1, "공식 2": F2, "조건 a·b = 0": H}
    for name in rules:
        m = countermodel([e for k, e in rules.items() if k != name], (LEFT, RIGHT))
        out.append(f"- {name} 없이: " + (f"나머지는 모두 참인데 목표는 거짓인 예를 찾음 (값 {m[0]}개짜리 세계)" if m else "예를 못 찾음"))
    return out, terms


def lean_file():
    import lean_export as L
    from common_search import prove
    rules = AXIOMS + [("T", two("x"), add("x", "x"))]
    U, V, X, Y = ("a",), ("b",), ("s",), ("t",)
    f1 = tuple(subst(e, {"u": U, "v": V}) for e in F1)
    f2 = tuple(subst(e, {"x": X, "y": Y}) for e in F2)
    lines = [L.HEADER.replace("experiment 5", "experiment 7").replace("lean_export.py", "pythagoras.py"),
             "axiom two : R → R", "axiom s : R", "axiom t : R"]
    lines += [L.decl(*r) for r in rules]
    cond = [("F1", *F1), ("F2", *F2), ("H", *H)]
    steps = [("F1", "->", (), {"u": A, "v": B}), ("H", "->", (1, 2, 1), {}),
             ("F2", "->", (), {"x": dot(A, A), "y": dot(B, B)})]

    def hyp(r):
        return L.decl(*r).replace("axiom ", "(") + ")"
    goal = f"{L.lean(LEFT)} = {L.lean(RIGHT)}"
    lines += ["", "-- SUFFICIENT: formula 1, formula 2 and a·b = 0 are assumptions here, nothing else is used",
              f"theorem sufficient {' '.join(map(hyp, cond))} : {goal} :=\n  {L.proof_term(LEFT, steps, cond)}",
              "#print axioms sufficient", ""]
    for name, (s, t) in (("formula1", f1), ("formula2", f2)):
        proof, made = prove(s, t, rules)
        print(name, "steps", len(proof), "terms made", made, file=sys.stderr)
        # a, b, s, t are arbitrary: bind them as variables
        b = "(a b : V)" if name == "formula1" else "(s t : R)"
        lines += [f"theorem {name} {b} : {L.lean(s)} = {L.lean(t)} :=\n  {L.proof_term(s, proof, rules)}", ""]
    lines += ["-- both formulas proved, so the assumptions can be removed",
              f"theorem pythagoras (H : {L.lean(H[0])} = {L.lean(H[1])}) : {goal} :=\n  sufficient formula1 formula2 H",
              "#print axioms pythagoras"]
    (HERE / "Pythagoras.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    out, _ = main()
    (HERE / "results.md").write_text("\n".join(out) + "\n")
    print("\n".join(out))
    lean_file()
