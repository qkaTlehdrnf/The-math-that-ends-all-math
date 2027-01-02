"""Write every proof twice: as text for people and as vectors for computers.

  proofs/0001.md ... 1000.md     pages for GitHub (linked from theorems.md)
  viewer/data/01.json ...        the same content for viewer/index.html
Both are made from the proof that solve.py finds and lean.py checks. Every sum
of vectors is added up again here before it is written.
"""
import html, json, os, re, sys
from multiprocessing import Pool

from engine import COORD, INT, AT, Prover, check
from load import HERE, load, prover
from poly import ONE, ZERO, P, atoms, lift, mmul, mono as mono_p, source
from pretty import Text, PARTIAL, mono, name as letter, poly, terms
from notes import NOTES

T = load(trace=True)
SHORT, LONG = 12, 420                               # steps shown one by one; longest expression repeated in full

# ---------- the formulas in general form: name -> (Korean name, statement, 1 if it follows from starting formulas) ----------
G = {
    "sin_zero": ("사인 0", "sin(0) = 0"), "cos_zero": ("코사인 0", "cos(0) = 1"),
    "sin_add": ("사인 덧셈 공식", "sin(p + q) = sin(p)·cos(q) + cos(p)·sin(q)"),
    "cos_add": ("코사인 덧셈 공식", "cos(p + q) = cos(p)·cos(q) − sin(p)·sin(q)"),
    "sin_neg": ("사인의 부호", "sin(−p) = −sin(p)"), "cos_neg": ("코사인의 부호", "cos(−p) = cos(p)"),
    "sin_add_half_pi": ("90도 더한 사인", "sin(p + π/2) = cos(p)", 1), "cos_add_half_pi": ("90도 더한 코사인", "cos(p + π/2) = −sin(p)", 1),
    "sin_sub_half_pi": ("90도 뺀 사인", "sin(p − π/2) = −cos(p)", 1), "cos_sub_half_pi": ("90도 뺀 코사인", "cos(p − π/2) = sin(p)", 1),
    "sin_pi_6": ("사인 30도", "sin(π/6) = 1/2"), "cos_pi_6": ("코사인 30도", "cos(π/6) = √3/2"),
    "sin_pi_4": ("사인 45도", "sin(π/4) = √2/2"), "cos_pi_4": ("코사인 45도", "cos(π/4) = √2/2"),
    "sin_pi_3": ("사인 60도", "sin(π/3) = √3/2"), "cos_pi_3": ("코사인 60도", "cos(π/3) = 1/2"),
    "sin_sq_add_cos_sq": ("사인·코사인 제곱의 합", "sin²(p) + cos²(p) = 1"),
    "exp_zero": ("e의 0제곱", "e⁰ = 1"), "exp_add": ("지수의 덧셈", "e^{p + q} = e^{p}·e^{q}"), "exp_neg": ("지수의 부호", "e^{−p} = 1/e^{p}"),
    "exp_log": ("지수와 로그는 서로 되돌린다", "e^{log(p)} = p"), "log_exp": ("로그와 지수는 서로 되돌린다", "log(e^{p}) = p"),
    "log_one": ("로그 1", "log(1) = 0"), "log_mul": ("곱의 로그", "log(pq) = log(p) + log(q)"), "log_div": ("몫의 로그", "log(p/q) = log(p) − log(q)", 1),
    "log_inv": ("역수의 로그", "log(1/p) = −log(p)"), "log_pw": ("거듭제곱의 로그", "log(p^{n}) = n·log(p)"), "log_sqrt": ("제곱근의 로그", "log(√(p)) = log(p)/2"),
    "sqrt_one": ("1의 제곱근", "√1 = 1"), "sqrt_zero": ("0의 제곱근", "√0 = 0"), "sqrt_mul": ("곱의 제곱근", "√(pq) = √(p)·√(q)"),
    "sqrt_div": ("몫의 제곱근", "√(p/q) = √(p)/√(q)", 1), "sqrt_inv": ("역수의 제곱근", "√(1/p) = 1/√(p)"),
    "sqrt_sq": ("제곱의 제곱근", "√(p²) = p (p는 양수)"), "sq_sqrt": ("제곱근의 제곱", "√(p)² = p"),
    "mul_inv": ("나눈 것을 다시 곱하기", "p·(1/p) = 1 (p는 0이 아님)"), "inv_num": ("숫자의 역수", "1/(m/n) = n/m"),
    "inv_mul": ("곱의 역수", "1/(pq) = (1/p)·(1/q)"), "inv_scale": ("숫자를 밖으로 빼기", "1/(3p) = (1/3)·(1/p) 처럼", 1),
    "inv_inv": ("역수의 역수", "1/(1/p) = p", 1), "inv_clear": ("분모 안의 분수 없애기", "1/p = d/(p·d)", 1),
    "one_pw": ("1의 거듭제곱", "1^{n} = 1"), "pw_zero": ("0제곱", "p⁰ = 1"), "pw_add": ("지수법칙(합)", "p^{m+n} = p^{m}·p^{n}"),
    "pw_succ": ("한 번 더 곱하기", "p^{n+1} = p^{n}·p", 1), "pw_pred": ("한 번 덜 곱하기", "p^{n−1} = p^{n}/p", 1), "pw_neg": ("음수 지수", "p^{−n} = 1/p^{n}"),
    "mul_pw": ("곱의 거듭제곱", "(pq)^{n} = p^{n}·q^{n}"), "inv_pw": ("역수의 거듭제곱", "(1/p)^{n} = 1/p^{n}"), "pw_pw": ("거듭제곱의 거듭제곱", "(p^{m})^{n} = p^{mn}"),
    "fubini": ("적분 순서 바꾸기", "∫_{x}∫_{y} f = ∫_{y}∫_{x} f"), "fubini'": ("적분 순서 바꾸기", "∫_{x}∫_{y} f = ∫_{y}∫_{x} f"),
}
WAY = {"D": "", "Dx": "x로 ", "Dy": "y로 ", "Dz": "z로 ", "Dt": "t로 "}
PLACE = {"at0": "x=a", "at1": "x=b", "X0": "x=a", "X1": "x=b", "Y0": "y=c", "Y1": "y=d", "Z0": "z=e", "Z1": "z=k"}
SIGN = {"Int": "∫", "Ix": "∫_{x}", "Iy": "∫_{y}", "Iz": "∫_{z}"}


def general(n):
    """(key, Korean name, statement, derived?)"""
    if n in G: return (n, *G[n][:2], len(G[n]) > 2)
    if "_of_" in n:
        d = n.split("_of_")[1]
        return n, "미분한 것을 적분하기(적분이 겹친 꼴)", f"{PARTIAL.get(d, '미분')}F를 같은 방향으로 적분하면 (끝에서의 F) − (처음에서의 F)", True
    op, _, rest = n.partition("_")
    if op in COORD:
        d = (lambda s: s + "′" if len(s) == 1 else f"({s})′") if op == "D" else (lambda s: PARTIAL[op] + (s if len(s) == 1 else f"({s})"))
        w, x = WAY[op] + "미분: ", COORD[op]
        table = {"const": ("변하지 않는 것", f"{d('c')} = 0"), "x": (f"{x} 자신", f"{d(x)} = 1"), "add": ("합", f"{d('f + g')} = {d('f')} + {d('g')}"),
                 "mul": ("곱", f"{d('fg')} = {d('f')}·g + f·{d('g')}"), "scale": ("상수배", f"{d('cf')} = c·{d('f')}", 1),
                 "sin": ("사인", f"{d('sin(f)')} = cos(f)·{d('f')}"), "cos": ("코사인", f"{d('cos(f)')} = −sin(f)·{d('f')}"), "exp": ("지수", f"{d('e^{f}')} = e^{{f}}·{d('f')}"),
                 "log": ("로그", f"{d('log(f)')} = {d('f')}/f"), "sqrt": ("제곱근", f"{d('√(f)')} = {d('f')}/(2√(f))"), "inv": ("역수", f"{d('1/f')} = −{d('f')}/f²"),
                 "pw": ("거듭제곱", f"{d('f^{n}')} = n·f^{{n−1}}·{d('f')}")}
        if rest in table: t = table[rest]; return n, w + t[0], t[1], len(t) > 2
        if rest in COORD: return "swap", "미분 순서 바꾸기", f"{PARTIAL[op]}{PARTIAL[rest]}f = {PARTIAL[rest]}{PARTIAL[op]}f", False
        return n, "미분과 적분의 순서 바꾸기", f"{PARTIAL[op]}{SIGN[rest]} f = {SIGN[rest]} {PARTIAL[op]}f", False
    if op in AT:
        e, w = (lambda s: (s if len(s) == 1 else f"({s})") + f"|_{{{PLACE[op]}}}"), f"{PLACE[op]}에서의 값: "
        table = {"const": ("변하지 않는 것", f"{e('c')} = c"), "x": (PLACE[op][0], f"{e(PLACE[op][0])} = {PLACE[op][2]}"), "add": ("합", f"{e('f + g')} = {e('f')} + {e('g')}"),
                 "mul": ("곱", f"{e('fg')} = {e('f')}·{e('g')}"), "inv": ("역수", f"{e('1/f')} = 1/({e('f')})"), "pw": ("거듭제곱", f"{e('f^{n}')} = ({e('f')})^{{n}}")}
        if rest in table: return (n, w + table[rest][0], table[rest][1], False)
        if rest in COORD or rest in INT or rest in AT:
            what = "미분" if rest in COORD else "적분" if rest in INT else "다른 방향의 끝 값"
            return n, f"끝 값과 {what}의 순서 바꾸기", "다른 방향의 계산이므로 어느 쪽을 먼저 해도 같다", False
        return n, w + {"sin": "사인", "cos": "코사인", "exp": "지수", "log": "로그", "sqrt": "제곱근"}[rest], f"{'e^{f}' if rest == 'exp' else rest.replace('sqrt', '√') + '(f)'}의 값은 f의 값을 먼저 넣고 계산해도 같다", False
    if op in INT:
        i, w = SIGN[op], {"Int": "적분: "}.get(op, INT[op][3] + "로 적분: ")
        t = {"add": ("합", f"{i}(f + g) = {i} f + {i} g"), "scale": ("상수배", f"{i} c·f = c·{i} f"), "zero": ("0", f"{i} 0 = 0"),
             "ftc": ("미적분학의 기본정리", "F를 미분한 것을 적분하면 (끝에서의 F) − (처음에서의 F)")}[rest]
        return n, w + t[0], t[1], False
    raise KeyError(n)


def given(i, t):
    k, *ds = i.args
    if k.startswith("at_"): return ("시작 값" if k.endswith("0") else "한 단계 뒤의 값"), None
    if k.startswith("ih"): return "앞 단계에서 맞다고 둔 식", None
    c = Text(t.kind).line(t.conds[int(re.match(r"h(\d+)", k)[1])])
    return "조건" + "".join(f"을 {COORD[d]}로 미분" if j == 0 else f", 다시 {COORD[d]}로 미분" for j, d in enumerate(reversed(ds))), c


def title(i, t):
    if i.name == "given": return given(i, t)[0]
    if i.name == "inside": return "안쪽을 먼저 정리"
    return general(i.name)[1]


class Recording(Prover):
    """Remembers the three stages of the last complete proof."""
    depth = 0

    def finish(self, p, steps, given=()):
        outer, self.depth = self.depth == 0, self.depth + 1
        if outer: self.rec = dict(p=p, steps=list(steps), cleared=None, found=None)
        try:
            return super().finish(p, steps, given)
        finally:
            self.depth -= 1

    def clear(self, p):
        out = super().clear(p)
        if self.depth == 1 and self.rec["cleared"] is None: self.rec["cleared"] = (out[0], list(out[1]), list(out[2]))
        return out

    def cancel(self, g, rounds=4, cap=6000):
        out = super().cancel(g, rounds, cap)
        if self.depth == 1: self.rec["found"] = (g, out)
        return out


# ---------- text for people ----------
def cut(s, n): return s if len(s) <= LONG else None


def flat(tree):
    """The terms one gets by opening all brackets, before equal terms are put together."""
    if tree[0] == "=": return [(m, c) for m, c in tree[1].key]
    if tree[0] == "^": return [(m, c) for m, c in flat_pow(flat(tree[1]), int(tree[2][1].const()))]
    a, b = flat(tree[1]), flat(tree[2])
    if tree[0] == "+": return a + b
    if tree[0] == "-": return a + [(m, -c) for m, c in b]
    if len(a) * len(b) > 400: raise OverflowError
    return [(mmul(m, n), c * d) for m, c in a for n, d in b]


def flat_pow(a, k):
    out = [((), ONE.const())]
    for _ in range(k):
        out = [(mmul(m, n), c * d) for m, c in out for n, d in a]
        if len(out) > 400: raise OverflowError
    return out


def line(q, i, t):
    """One use of a formula."""
    out = {"n": title(i, t), "e": f"{poly(i.left)} = {poly(i.right)}"}
    if i.name == "given" and given(i, t)[1] and (len(i.args) > 1 or out["e"] != given(i, t)[1]): out["w"] = given(i, t)[1]
    if i.sub and i.sub[3]: out["sub"] = [line(None if a == ONE else a, b, t) for a, b in i.sub[3]]
    if q is not None: out["q"] = poly(q)
    return out


def grouped(ls):
    """Put lines with the same formula together (each line is true by itself, so the order does not matter)."""
    out = {}
    for l in ls: out.setdefault(l["n"], []).append(l)
    return [{"n": n, "many": v} if len(v) > 1 else v[0] for n, v in out.items()]


def running(p, steps, t):
    ls = []
    for q, i in steps:
        p = p - q * (i.left - i.right)
        l = line(None, i, t)
        s = poly(p)
        l["now"] = s if len(s) <= LONG else f"(항 {len(p.d)}개짜리 식)"
        ls.append(l)
    return ls


def expand(side, p, label):
    """'(a + b)^2 opens to a^2 + ab + ab + b^2, together a^2 + 2ab + b^2'"""
    whole = poly(p)
    short = whole if len(whole) <= 1500 else f"항 {len(p.d)}개짜리 식(전체는 벡터 형태에 있음)"
    try: ts = flat(source(side))
    except OverflowError: ts = []
    ts = [(m, c) for m, c in ts if c]
    if len(p.d) < len(ts) <= 24: return [["p", f"{label}의 괄호를 풀면"], ["f", terms(ts)], ["p", "같은 것끼리 모으면"], ["f", short]]
    return [["p", f"{label}의 괄호를 풀고 모으면" if source(side)[0] != "=" else f"{label}은"], ["f", short]]


def human(l, r, factors, steps, rec, t):
    out, g = [], l - r
    if not steps:
        out += expand(l, l, "왼쪽") + expand(r, r, "오른쪽")
        return out + [["p", "둘이 똑같습니다. 공식을 하나도 쓰지 않고, 괄호를 풀기만 해도 끝납니다."]]
    s = poly(g)
    out += [["p", "왼쪽에서 오른쪽을 뺀 식이 0이 되면 두 쪽은 같습니다. 빼고 괄호를 풀면"], ["f", s if len(s) <= 1500 else f"항 {len(g.d)}개짜리 식(전체는 벡터 형태에 있음)"]]
    if rec["steps"]:
        out.append(["h", "공식으로 바꾸기"])
        if len(rec["steps"]) <= SHORT:
            out += [["p", "아래 공식을 차례로 써서 식의 일부를 바꿉니다."], ["s", running(g, rec["steps"], t)]]
        else:
            out += [["p", f"아래 {len(rec['steps'])}개의 등식으로 식의 일부를 바꿉니다. 등식 하나하나가 그 자체로 맞는 말이고, 같은 공식을 쓴 것끼리 묶어 적었습니다."],
                    ["s", grouped([line(None, i, t) for _, i in rec["steps"]])]]
        s = poly(rec["p"])
        if rec["p"].d and (len(rec["steps"]) > SHORT): out += [["p", "모두 바꾸고 나면 이것이 남습니다."], ["f", s if len(s) <= 1500 else f"항 {len(rec['p'].d)}개짜리 식"]]
    p, fac, more = rec["cleared"]
    if fac:
        out += [["h", "분모 없애기"], ["p", "식에 곱하는 분모: " + ", ".join(f"{poly(d)}" + (f" ({k}번)" if k > 1 else "") for d, k in fac) + " — 이 값은 0이 아니므로 곱해도 식이 0인지 아닌지는 달라지지 않습니다. 곱하고 정리하면"],
                ["f", poly(p) if len(poly(p)) <= 1500 else f"항 {len(p.d)}개짜리 식"]]
        rest = [i for _, i in more if i.name != "mul_inv"]
        if rest: out += [["p", "이때 쓴 등식"], ["s", grouped([line(None, i, t) for i in rest])]]
    if rec["found"]:
        h, found = rec["found"]
        out.append(["h", "남은 것을 지우기"])
        if h != p: out += [["p", "0이 아닌 것을 한 번 더 곱해 둡니다."], ["f", poly(h)]]
        ls = [line(q, i, t) for q, i in found]
        out.append(["p", "남은 식은 아래 등식의 (왼쪽 − 오른쪽)에 ‘곱하는 값’을 곱해 모두 더한 것과 정확히 같습니다. 등식마다 (왼쪽 − 오른쪽)은 0이므로 남은 식도 0입니다."])
        out.append(["s", ls if len(ls) <= 40 else grouped(ls)])
    else: out.append(["p", "남는 것이 0입니다."])
    return out + [["p", "그래서 왼쪽과 오른쪽은 같습니다. 증명 끝."]]


# ---------- vectors for computers ----------
def vectors(l, r, factors, steps, t, extra, seen):
    """axes, goal, one vector per formula use; the vectors add up to the goal."""
    assert check(l, r, factors, steps)
    goal = l - r
    for d, k in factors: goal = goal * d ** k
    rows = [(q, i, q * (i.left - i.right)) for q, i in steps]
    axes = {}
    for v in ([l, r] if not steps else []) + [goal, *(v for *_, v in rows)]:
        for m, _ in v.key: axes.setdefault(m, len(axes) + 1)
    vec = lambda v: [[axes[m], str(c)] for m, c in sorted(v.d.items(), key=lambda x: axes[x[0]])]
    total = sum((v for *_, v in rows), ZERO)
    assert total == goal
    out = {"axes": [[str(mono_p(m)), mono(m, 1)] for m in axes], "goal": vec(goal), "rows": []}
    if factors: out["times"] = [[poly(d), k] for d, k in factors]
    if not steps: out["left"], out["right"] = vec(l), vec(r)
    for q, i, v in rows:
        row = {"n": title(i, t), "q": poly(q), "e": f"{poly(i.left)} = {poly(i.right)}", "v": vec(v)}
        if i.sub and i.sub[0] != i.sub[1]:
            key = (i.sub[0], i.sub[1])
            if key not in seen:
                seen[key] = len(seen) + 1
                extra.append(None)
                k = len(extra) - 1
                extra[k] = {"k": seen[key], "e": f"{poly(i.sub[0])} = {poly(i.sub[1])}", **vectors(*i.sub, t, extra, seen)}
            row["by"] = seen[key]
        out["rows"].append(row)
    return out


PART = {"cplx": ["실수부", "허수부"], "geo2": ["x 성분", "y 성분"], "geo3": ["x 성분", "y 성분", "z 성분"], "vcalc": ["x 성분", "y 성분", "z 성분"], "ns": ["x 성분", "y 성분", "z 성분"]}


def part_name(t, k, n):
    if n == 1: return ""
    if n in (4, 9): return f"{k // round(n ** .5) + 1}행 {k % round(n ** .5) + 1}열"
    names = PART.get(t.kind, [])
    return names[k] if len(names) == n else f"{k + 1}번째 성분"


def walk(steps):
    for _, i in steps:
        yield i
        if i.sub: yield from walk(i.sub[3])


def statement(t):
    x = Text(t.kind)
    if t.kind == "sum": return f"{x.wrap_sum(t.term)} = {x.text(t.formula)}"
    return x.line(t.claim)


def one(k):
    t, x = T[k], Text(T[k].kind)
    out = {"no": k + 1, "name": t.name, "area": t.area, "claim": statement(t), "code": t.claim, "goals": []}
    conds = [x.line(c) for c in t.conds]
    if conds: out["conds"] = conds
    if t.states:
        out["seq"] = [[letter(a), x.text(b), x.text(c)] for a, b, c in (re.match(r"(\w)=(.*)->(.*)", s.strip()).groups() for s in re.split(r",\s*(?=\w=)", t.states))]
        if t.kind == "sum": out["seqclaim"] = x.line(t.claim)
    if t.name in NOTES: out["note"] = NOTES[t.name]
    used, side, count = {}, {}, 0
    for label in dict.fromkeys(g[0] for g in t.goals):
        group = [g for g in t.goals if g[0] == label]
        for j, (_, l, r, h, w) in enumerate(group):
            pr = prover(t, h, w)
            pr.__class__ = Recording
            factors, steps = pr.prove(l, r)
            extra = []
            vec = vectors(l, r, factors, steps, t, extra, {})
            if extra: vec["extra"] = extra
            names = [{"처음": "1단계. 처음에 맞다", "다음": "2단계. 한 번 맞으면 그다음에도 맞다"}.get(label, ""), part_name(t, j, len(group))]
            body = human(l, r, factors, steps, pr.rec, t) if l != r or steps or len(group) == 1 else [["p", "양쪽이 처음부터 똑같습니다."]]
            out["goals"].append({"t": " · ".join(n for n in names if n), "goal": f"{poly(l)} = {poly(r)}" if len(poly(l) + poly(r)) < 1500 else "", "human": body, "vec": vec})
            for i in walk(steps):
                if i.name != "inside":
                    count += 1
                    if i.name != "given": used.setdefault(general(i.name)[1:], 0); used[general(i.name)[1:]] += 1
                for s, p in i.side:
                    if s in ("Ne", "Pos", "Nat") and not (p.const() and p.const() > 0): side[f"{poly(p)}" + {"Ne": " ≠ 0", "Pos": " > 0", "Nat": ": 0 이상의 정수"}[s]] = 1
    out["uses"] = count
    out["formulas"] = [[a, b, int(c), n] for (a, b, c), n in sorted(used.items(), key=lambda kv: -kv[1])]
    if side: out["side"] = list(side)
    return out


def number(R):
    """One numbering of the axes for all proofs: the same product always has the same number.
    A new axis goes to the end of the table, so older vectors stay valid (they are 0 there)."""
    table, users = {}, {}
    def go(v, no):
        ids = []
        for key, text in v["axes"]:
            if key not in table: table[key] = [len(table) + 1, text]
            ids.append(table[key][0])
            users.setdefault(key, set()).add(no)
        new = lambda e: sorted([ids[a - 1], c] for a, c in e)
        for f in ("goal", "left", "right"):
            if f in v: v[f] = new(v[f])
        for r in v["rows"]: r["v"] = new(r["v"])
        v["axes"] = sorted([i, t] for i, (_, t) in zip(ids, v["axes"]))
        for e in v.get("extra", []): go(e, no)
    for d in R:
        for g in d["goals"]: go(g["vec"], d["no"])
    return table, users


# ---------- Markdown ----------
def md(s):
    s = html.escape(s, quote=False).replace("*", "&#42;").replace("~", "&#126;")
    while True:
        new = re.sub(r"\^\{([^{}]*)\}", r"<sup>\1</sup>", re.sub(r"_\{([^{}]*)\}", r"<sub>\1</sub>", s))
        if new == s: return s.replace("_", "&#95;").replace("[", "&#91;")
        s = new


def md_lines(ls, pad=""):
    out = []
    for k, l in enumerate(ls, 1):
        if "many" in l:
            out.append(f"{pad}{k}. **{l['n']}** ({len(l['many'])}번)")
            for x in l["many"]:
                out.append(f"{pad}   - {md_one(x)}")
                if "sub" in x: out += md_lines(x["sub"], pad + "     ")
            continue
        out.append(f"{pad}{k}. **{l['n']}**: {md_one(l)}")
        if "now" in l: out[-1] += f"<br>바꾸면: {md(l['now'])}"
        if "sub" in l: out += md_lines(l["sub"], pad + "   ")
    return out


def md_one(l):
    s = md(l["e"])
    if "q" in l: s += f" <br>곱하는 값: {md(l['q'])}"
    if "w" in l: s += f" <br>(조건 {md(l['w'])} 을 정리한 것)"
    return s


def md_vec(v):
    show = lambda e: "{" + ", ".join(f"{a}: {c}" for a, c in e) + "}"
    out = ["이 증명에 나오는 칸(칸 번호는 1000개 증명에서 모두 같은 뜻입니다):", "", ", ".join(f"{k}번 = {md(a)}" for k, a in v["axes"]) or "(없음)", ""]
    if "times" in v: out += ["목표에 미리 곱한 분모: " + ", ".join(md(d) + (f" ({k}번)" if k > 1 else "") for d, k in v["times"]), ""]
    if "left" in v: return out + [f"- 왼쪽 벡터 `{show(v['left'])}`", f"- 오른쪽 벡터 `{show(v['right'])}`", f"- 빼면 `{show(v['goal'])}` (0 벡터)", ""]
    out += [f"- **목표 벡터** `{show(v['goal'])}`", "", "더하는 벡터:", ""]
    for k, r in enumerate(v["rows"], 1): out.append(f"{k}. `{show(r['v'])}`<br>{r['n']}: {md(r['e'])}, 곱하는 값 {md(r['q'])}" + (f" (보조 계산 {r['by']})" if "by" in r else ""))
    return out + ["", f"위 {len(v['rows'])}개를 더하면 목표 벡터와 모든 칸이 같습니다.", ""]


def page(d):
    n = d["no"]
    nav = " · ".join(([f"[← {n - 1}번]({n - 1:04d}.md)"] if n > 1 else []) + [f"[목록](../theorems.md)"] + ([f"[{n + 1}번 →]({n + 1:04d}.md)"] if n < len(T) else []))
    out = [f"# {n}. {d['name']}", "", nav, "", f"> {md(d['claim'])}", ""]
    if "conds" in d: out += ["조건: " + ", ".join(md(c) for c in d["conds"]), ""]
    if "seq" in d: out += ["수의 규칙: " + ", ".join(f"{a}의 첫 값은 {md(b)}, 다음 값은 {md(c)}" for a, b, c in d["seq"]) + (f". 그러면 {md(d['seqclaim'])}" if "seqclaim" in d else ""), ""]
    out += [f"공식을 {d['uses']}번 썼습니다. **[사람이 읽는 글](#사람이-읽는-글)** · **[컴퓨터가 읽는 벡터](#컴퓨터가-읽는-벡터)** · [출발한 공식](#출발한-공식)", "", "## 사람이 읽는 글", ""]
    if "note" in d: out += ["**큰 줄기.** " + "\n\n".join(md(s) for s in d["note"]), ""]
    if "seq" in d: out += ["처음에 맞다는 것과, 한 번 맞으면 그다음에도 맞다는 것을 보이면 끝없이 이어서 모두 맞습니다(귀납법).", ""]
    for g in d["goals"]:
        if g["t"]: out += [f"### {g['t']}", ""]
        if g["goal"] and (g["t"] or d["goals"][1:]): out += [f"보일 것: {md(g['goal'])}", ""]
        for b in g["human"]:
            if b[0] == "h": out += [f"#### {b[1]}", ""]
            elif b[0] == "p": out += [md(b[1]), ""]
            elif b[0] == "f": out += [f"> {md(b[1])}", ""]
            else: out += md_lines(b[1]) + [""]
    out += ["## 컴퓨터가 읽는 벡터", "", "1000개 증명이 칸 번호표 하나([axes.json](axes.json))를 함께 씁니다. 그래서 한 증명의 벡터를 다른 증명의 벡터와 바로 더하거나 비교할 수 있습니다. `{1: 2, 3: -1}`은 1번 칸이 2, 3번 칸이 −1이고 나머지 칸은 모두 0이라는 뜻입니다. 공식 하나는 (왼쪽 − 오른쪽)을 벡터로 적고 ‘곱하는 값’을 곱한 것입니다.", ""]
    for g in d["goals"]:
        if g["t"]: out += [f"### 벡터: {g['t']}", ""]
        out += md_vec(g["vec"])
        for e in g["vec"].get("extra", []): out += [f"#### 보조 계산 {e['k']}: {md(e['e'])}", ""] + md_vec(e)
    out += ["## 출발한 공식", ""]
    if d["formulas"]:
        out += ["아래 공식은 이 증명에서 새로 증명하지 않고 가져다 썼습니다. ‘유도’는 출발 공식에서 바로 나오는 것으로, Lean이 그 과정도 검사했습니다.", ""]
        out += [f"- **{a}** ({'유도' if c else '출발 공식'}, {n}번): {md(b)}" for a, b, c, n in d["formulas"]]
    else: out.append("더하기와 곱하기의 기본 성질" + (", 그리고 위에 적은 조건만" if d["uses"] else "만") + " 썼습니다.")
    if "side" in d: out += ["", "이 증명이 함께 쓰는 전제: " + ", ".join(md(s) for s in d["side"])]
    return "\n".join(out) + "\n\n---\nAI 에이전트(Claude)가 증명 프로그램의 출력으로 만든 글입니다. 같은 증명을 Lean 4도 검사했습니다.\n"


if __name__ == "__main__":
    only = [int(a) - 1 for a in sys.argv[1:]]
    with Pool() as pool: R = pool.map(one, only or range(len(T)), 5)
    os.makedirs(f"{HERE}/proofs", exist_ok=True)
    table, users = number(R)
    for d in R: open(f"{HERE}/proofs/{d['no']:04d}.md", "w").write(page(d))
    if not only:
        rows = [json.dumps({"axis": i, "is": k, "theorems": len(users[k])}, ensure_ascii=False) for k, (i, _) in table.items()]
        open(f"{HERE}/proofs/axes.json", "w").write("[\n" + ",\n".join(rows) + "\n]\n")
        print(len(table), "axes,", sum(len(u) > 1 for u in users.values()), "used by more than one theorem;", sum(any(len(users[k]) > 1 for k in users if d["no"] in users[k]) for d in R), "theorems share an axis with another")
        os.makedirs(f"{HERE}/viewer/data", exist_ok=True)
        dump = lambda rows, f: open(f"{HERE}/viewer/data/{f}.json", "w").write("[\n" + ",\n".join(json.dumps(r, ensure_ascii=False, separators=(",", ":")) for r in rows) + "\n]\n")
        dump([[d["no"], d["name"], d["area"], d["claim"], d["uses"], d.get("conds", [])] for d in R], "list")
        for c in range(0, len(R), 50): dump(R[c:c + 50], f"{c // 50:02d}")
