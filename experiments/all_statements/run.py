"""Prove everything in theorems.py, check it, try to prove the false statements, and write results.json and proofs.md."""
import json, signal, time
from multiprocessing import Pool
from check import check, rows
from prove import prove
from statements import Language, WITNESS, leaves
from text import Writer
from theorems import T, WRONG

LIMIT = 10


def stop(*a): raise TimeoutError


def job(k):
    kind, n = k
    name, axioms, goal, o = (T if kind == "true" else WRONG)[n]
    signal.signal(signal.SIGALRM, stop); signal.alarm(LIMIT)
    at = time.time()
    try: p = prove(axioms, goal, **o)
    except TimeoutError: p = "time"
    signal.alarm(0)
    r = dict(name=name, seconds=round(time.time() - at, 2), hints=bool(o.get("hints")), numbers=bool(o.get("numbers")))
    if kind == "wrong" or p in (None, "time"): return {**r, "result": {"time": "stopped", None: "no proof"}.get(p, "PROOF") if isinstance(p, (str, type(None))) else "PROOF"}, None, []
    lines, t = p
    v = [x for x in rows(lines, t)]
    r.update(result="proved" if check(axioms, goal, o.get("numbers", False), p) else "REJECTED", lines=len(lines), vectors=len(v), largest=max(len(x[1]) for x in v))
    return r, page(n, name, axioms, goal, lines, v), sorted({repr(a) for _, _, e in lines for a in leaves(e)})


KIND = {"axiom": "주어진 것", "goal": "목표가 거짓이라면", "open": "열기", "put": "넣기", "numbers": "수의 계산", "equal": "같은 것 바꾸기"}


def page(n, name, axioms, goal, lines, v):
    w = Writer()
    text = [(KIND[k] + (f" ({y})" if k == "axiom" else f" ({w.poly(y[1])})" if k == "put" else ""), w.form(e)) for k, y, e in lines]
    out = [f"## {n + 1}. {name}", "", *[f"- 주어진 것 ({a}): `{b}`" for a, b in axioms], f"- **목표**: `{goal}`", ""]
    done, mean = 0, []
    if w.meaning: out += ["이름을 붙인 것 (그런 x가 있다면 그것, 없다면 아무것):", "", *[f"- `{c}`: `{m}`인 x" for c, m in w.meaning], ""]
    out += ["쓴 줄:", "", "| | 까닭 | 내용 |", "|---|---|---|"] + [f"| {i + 1} | {a} | `{b}` |" for i, (a, b) in enumerate((a, b.replace("|", "\\|")) for a, b in text)]
    out += ["", f"벡터 {len(v)}개의 합 = 1 (빈 칸에서 1, 나머지 칸은 모두 0)", ""]
    if len(v) <= 9:
        facts = list(dict.fromkeys(a for _, x in v for m in x for a, _ in m))
        letter = {a: "ABCDEFGHIJKLMNOP"[i] for i, a in enumerate(facts)}
        cell = lambda m: "·".join(("" if s else "~") + letter[a] for a, s in sorted(m, key=lambda z: letter[z[0]])) or "(빈 칸)"
        cells = sorted({m for _, x in v for m in x}, key=lambda m: (len(m), cell(m)))
        out += [*[f"- {letter[a]} = `{w.fact(a)}`" for a in facts], "", "| 벡터 | " + " | ".join(map(cell, cells)) + " |", "|---|" + "---|" * len(cells)]
        for what, x in v:
            out.append("| " + (f"{letter[what[1]]}인가?" if isinstance(what, tuple) else f"{what + 1}번 줄과 어긋남") + " | " + " | ".join(str(x.get(m, 0)) for m in cells) + " |")
        out += ["| **합** | " + " | ".join(str(sum(x.get(m, 0) for _, x in v)) for m in cells) + " |", ""]
    return "\n".join(out)


if __name__ == "__main__":
    jobs = [("true", n) for n in reversed(range(len(T)))] + [("wrong", n) for n in range(len(WRONG))]
    with Pool(4) as pool: got = dict(zip(jobs, pool.map(job, jobs, chunksize=1)))
    good = [got["true", n] for n in range(len(T))]
    seen = {}
    for _, _, axes in good:
        for a in axes: seen[a] = seen.get(a, 0) + 1
    out = dict(true=[r for r, _, _ in good], wrong=[got["wrong", n][0] for n in range(len(WRONG))], axes=len(seen), shared=sum(c > 1 for c in seen.values()))
    json.dump(out, open("results.json", "w"), ensure_ascii=False, indent=1)
    head = "# 증명 32개를 벡터의 합으로\n\n> AI 에이전트가 만든 프로그램 `run.py`가 쓴 파일입니다. 기호: `all` 모든, `ex` 어떤(있다), `~` 아니다, `&` 그리고, `|` 또는, `->` 이면, `<->` 서로 같은 뜻. 읽는 법은 [README.md](README.md)에 있습니다.\n\n"
    open("proofs.md", "w").write(head + "\n".join(p for _, p, _ in good if p))
    for r in out["true"] + out["wrong"]: print(r)
    print(out["axes"], out["shared"])
