"""Collect the runs into results.md.   python3 report.py"""
import json
import subprocess
from collections import Counter
from statistics import median

from check_vectors import rows
from common import HERE, load
from compare import EPROVER, eprover
from terms import show


def table(head, body):
    return ["| " + " | ".join(head) + " |", "|" + " --- |" * len(head)] + ["| " + " | ".join(map(str, r)) + " |" for r in body] + [""]


def main():
    out = ["# 결과 (report.py가 만든 파일)", "", "## 1. 같은 368문제를 여러 방법으로", ""]
    res = {}
    for f in ("direction", "search", "lemmas", "derive", "join", "eprover"):
        for i, m, r in json.load(open(HERE / "runs" / f"{f}.json")):
            ok = r.get("solved", r.get("proof") is not None)
            res.setdefault(m, {})[i] = ok, r["sec"]
    body = []
    for m, name in (("axioms only", "공리 쪽에서만 (1.5초)"), ("goal only", "목표 쪽에서만 (1.5초)"),
                    ("two-way", "양쪽에서"), ("docking", "양쪽 + 접합면"),
                    ("docking + goal", "양쪽 + 접합면 + 목표와 닮은 식부터"),
                    ("docking + goal + lemmas", "위 + 앞에서 증명한 정리 재사용(Mathlib 순서)"),
                    ("derive", "위의 것 + 필요한 중간 정리를 목표에서 뽑기"), ("join", "공식끼리 맞물려 새 공식 만들기 + 목표 쪽 탐색"),
                    ("E", "기존 증명기 E 3.0")):
        r = res[m]
        cell = lambda part: f"{sum(v[0] for k, v in r.items() if k.startswith(part))}/{sum(k.startswith(part) for k in r)}" if any(k.startswith(part) for k in r) else "-"
        body.append([name, cell("mathlib"), cell("magma")])
        if m == "two-way":
            fast = {k: (v[0] and v[1] <= 1.5, 0) for k, v in r.items()}
            c = lambda part: f"{sum(v[0] for k, v in fast.items() if k.startswith(part))}/{sum(k.startswith(part) for k in fast)}"
            body.append(["양쪽에서 (1.5초 안에 푼 것만)", c("mathlib"), c("magma")])
    out += table(["방법", "Mathlib", "등식 이론"], body)
    fresh = {}
    for _, m, r in json.load(open(HERE / "runs" / "fresh.json")):
        fresh.setdefault(m, []).append((r["solved"], r["sec"]))
    out += ["처음 보는 등식 이론 문제 400개(방법을 다 고친 뒤에 뽑음):", ""]
    out += table(["방법", "푼 수", "시간 중앙값(초)", "시간 합(초)"],
                 [[{"join": "공식끼리 맞물리기 + 목표 쪽 탐색", "E": "기존 증명기 E 3.0"}[m], f"{sum(x[0] for x in v)}/{len(v)}",
                   median(x[1] for x in v), round(sum(x[1] for x in v))] for m, v in fresh.items()])
    R = rows()
    solved, open_ = [r for r in R if r["kind"] == "solved"], [r for r in R if r["kind"] == "open"]
    out += ["## 2. 1000개를 쉬운 것부터", ""]
    body, total = [], 0
    for k in (1, 2, 3, 4):
        s = [r for r in solved if r["round"] == k]
        total += len(s)
        c = Counter(r["way"] for r in s)
        steps = [len(r["proof"]) + sum(len(x[3]) for x in r["lemmas"]) for r in s]
        body.append([k, len(s), total, c["direct"], c["joined"], c["derived"], median(steps), max(steps)])
    out += table(["단계", "새로 증명", "누적", "바로", "공식끼리 맞물려", "목표에서 중간 정리를 뽑아", "단계 수 중앙값", "최대"], body)
    reuse = sum(any(x[0][0] == "T" and isinstance(x[0], str) for x in r["rules"]) for r in solved)
    lem = [r for r in solved if r["lemmas"]]
    out += [f"- 앞에서 증명한 정리를 가져다 쓴 것: {reuse}개", f"- 중간 정리를 새로 만들어 쓴 것: {len(lem)}개, 중간 정리 {sum(len(r['lemmas']) for r in lem)}개", ""]
    goals = {p["id"]: p for p in load("magma416")}
    out += ["## 3. 못 푼 것", ""]
    body = []
    for r in open_:
        p = goals[r["id"]]
        e = eprover(p)[2]
        plain = lambda t: show(t).replace("c_", "").replace("v_", "").replace("*", "◇")
        body.append([p["name"], "`" + " = ".join(plain(x) for x in p["rules"][0][1:]) + "`", "`" + " = ".join(map(plain, (p["s"], p["t"]))) + "`",
                     p["cls"].split("(")[1][:-1], f"{e['sec']}초" if e["solved"] else "못 풂"])
    out += table(["함의", "가정", "목표", "원래 증명", "E"], body)
    (HERE / "results.md").write_text("\n".join(out))
    print("\n".join(out))


if __name__ == "__main__":
    main()
