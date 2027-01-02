"""Prove the whole catalog, easy to hard, and write the list (theorems.md, results.json)."""
import json, multiprocessing as mp, sys, time
from collections import Counter

from engine import Fail, check
from load import load, prover

T = load()


def formulas(steps):
    """Every formula instance used, also inside the formulas that carry their own small proof."""
    for _, i in steps:
        if i.sub: yield from formulas(i.sub[3])
        if i.name != "inside": yield i.name


def work(i):
    t0, used, err = time.time(), [], None
    try:
        for _, l, r, h, w in T[i].goals:
            factors, steps = prover(T[i], h, w).prove(l, r)
            if not check(l, r, factors, steps): raise Fail("the vectors do not add up to the goal")
            used += formulas(steps)
    except Fail as e: err = str(e)
    return dict(no=i + 1, name=T[i].name, area=T[i].area, claim=T[i].claim, conditions=T[i].conds, sequence=T[i].states,
                solved=err is None, steps=len(used), formulas=sorted(set(used)), seconds=round(time.time() - t0, 3), error=err)


if __name__ == "__main__":
    with mp.Pool() as pool: R = pool.map(work, range(len(T)), 10)
    json.dump(R, open("results.json", "w"), ensure_ascii=False, indent=0)
    ok = [r for r in R if r["solved"]]
    print(f"{len(ok)}/{len(R)} proved, {sum(r['steps'] for r in ok)} formula uses, {sum(r['seconds'] for r in R):.1f} s of work")
    print("most used:", Counter(f for r in ok for f in r["formulas"]).most_common(12))
    out, area = ["# 잘 알려진 쉬운 정리 1000개", "", "**정리 이름을 누르면 증명이 나옵니다.** 증명마다 사람이 읽는 글과 컴퓨터가 읽는 벡터가 따로 있습니다.", "", "AI 에이전트가 만든 목록입니다. 숫자는 번호, 괄호 안은 증명에 쓴 공식의 횟수입니다(0은 식을 펼치기만 하면 되는 정리).",
                 "기호: `d2(A,B)`는 두 점 사이 거리의 제곱, `sq(A)`는 길이의 제곱, `dot`은 내적, `cross`는 외적, `D`는 미분, `Int`는 a부터 b까지의 적분, `rect`와 `box`는 직사각형과 직육면체 위의 적분입니다. 그 밖의 기호는 README에 있습니다.", ""], None
    for r in R:
        if r["area"] != area:
            area = r["area"]
            out += ["", f"## {area} ({sum(q['area'] == area for q in R)}개)", ""]
        line = f"{r['no']}. [**{r['name']}**](proofs/{r['no']:04d}.md) ({r['steps']}): "
        if r["sequence"]: line += f"`{r['sequence']}` 이면 `{r['claim']}`"
        else: line += f"`{r['claim']}`"
        if r["conditions"]: line += " (조건: " + ", ".join(f"`{c}`" if "=" in c else f"`{c} = 0`" for c in r["conditions"]) + ")"
        out.append(line)
    open("theorems.md", "w").write("\n".join(out) + "\n")
