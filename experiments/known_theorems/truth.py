"""Independent check of the catalog with ordinary floating-point numbers:
  * can the conditions of a theorem really be met? (find numbers that meet them)
  * is the claim true for those numbers?
Conditions about functions (calculus) are checked with sympy examples instead."""
import math, sys
import numpy as np, sympy as S
from load import *
from engine import atoms, of_atom
from load import prover

F1 = {"sin": math.sin, "cos": math.cos, "exp": math.exp, "log": math.log, "sqrt": math.sqrt, "inv": lambda x: 1 / x}


def num(p, e):
    return sum(float(c) * np.prod([val(a, e) ** k for a, k in m]) for m, c in p.d.items())


def val(a, e):
    if a[0] == "v": return e[a[1]]
    if a[0] == "pw": return num(a[1], e) ** num(a[2], e)
    return F1[a[0]](num(a[1], e))


def names_in(p): return {a[1] for a in atoms(p) if a[0] == "v"}.union(*(names_in(q) for a in atoms(p) if a[0] != "v" for q in a[1:]))


def sides(th, j):
    """What the proof of goal j silently assumed: 'this is not 0', 'this is positive', 'this is constant', ..."""
    _, l, r_, h, w_ = th.goals[j]
    factors, steps = prover(th, h, w_).prove(l, r_)
    out = [("Ne", d_) for d_, _ in factors]
    def walk(steps):
        for _, i in steps:
            out.extend(i.side)
            if i.sub:
                out.extend(("Ne", d_) for d_, _ in i.sub[2])
                walk(i.sub[3])
    walk(steps)
    return list(dict.fromkeys(out))


def holds(kind, x):
    return abs(x) > 1e-9 if kind == "Ne" else x.real > 0 and abs(complex(x).imag) < 1e-9 if kind == "Pos" else abs(x - round(x)) < 1e-9 and x > -.5


def try_numbers(goals, hyps, ne, rng, assumed=()):
    vs = sorted(set().union(*(names_in(p) for p in [*hyps, *ne, *(q for _, q in assumed), *(p for g in goals for p in g)])) - {"pi"})
    flat = lambda p: [a for a in atoms(p)] + [b for a in atoms(p) if a[0] != "v" for q in a[1:] for b in flat(q)]
    positive = any(a[0] in ("pw", "sqrt", "log") for g in goals for p in g for a in flat(p))
    for k in range(400):
        x = rng.uniform(.3, 1.6, len(vs)) * (1 if positive or rng.random() < .5 else rng.choice([-1, 1], len(vs)))
        if k > 200: x = x + 1j * rng.uniform(.3, 1.6, len(vs))      # cube roots of 1, i, ...
        env = lambda x: {**dict(zip(vs, x)), "pi": math.pi}
        try:
            for _ in range(60):                     # Newton steps onto the conditions
                if not hyps: break
                r = np.array([num(h, env(x)) for h in hyps])
                if abs(r).max() < 1e-12: break
                J = np.array([[(num(h, env(x + 1e-6 * u)) - num(h, env(x - 1e-6 * u))) / 2e-6 for u in np.eye(len(vs))] for h in hyps])
                x = x - np.linalg.lstsq(J, r, rcond=None)[0]
            e = env(x)
            if abs(x).max(initial=0) > 50 or any(abs(num(h, e)) > 1e-10 for h in hyps) or any(abs(num(d, e)) < 1e-3 for d in ne): continue
            if any(not holds(kd, num(q, e)) for kd, q in assumed): continue
            if hyps and sum(abs(x) > 1e-3) < min(2, len(vs)): continue
            return bool(max(abs(num(l, e) - num(r, e)) / (1 + abs(num(l, e))) for l, r in goals) < 1e-7)
        except (ValueError, ZeroDivisionError, OverflowError, np.linalg.LinAlgError): continue
    return None


# ---- calculus: one real example for every theorem that has conditions ----
x, y, z, t = S.symbols("x y z t", real=True)
def ev(p, e): return sum((S.Rational(c.numerator, c.denominator) * S.prod([eva(a, e) ** k for a, k in m]) for m, c in p.d.items()), S.Integer(0))
AX = {"D": x, "Dx": x, "Dy": y, "Dz": z, "Dt": t}
ENDS = {"at0": (x, "a"), "at1": (x, "b"), "X0": (x, "a"), "X1": (x, "b"), "Y0": (y, "c"), "Y1": (y, "d"), "Z0": (z, "e"), "Z1": (z, "k")}
INTS = {"Int": (x, "a", "b"), "Ix": (x, "a", "b"), "Iy": (y, "c", "d"), "Iz": (z, "e", "k")}
def eva(a, e):
    f = a[0]
    if f == "v": return e[a[1]]
    u = ev(a[1], e)
    if f in AX: return S.diff(u, AX[f])
    if f in ENDS: return u.subs(ENDS[f][0], e[ENDS[f][1]])
    if f in INTS:
        v, lo, hi = INTS[f]
        g = S.integrate(S.expand(u), v)
        return g.subs(v, e[hi]) - g.subs(v, e[lo])
    if f == "pw": return u ** ev(a[2], e)
    return {"sin": S.sin, "cos": S.cos, "exp": S.exp, "log": S.log, "sqrt": S.sqrt, "inv": lambda q: 1 / q}[f](u)


def zero(q):
    pts = [dict(zip((x, y, z, t), v)) for v in ((.31, .47, .59, .23), (.62, .83, .37, .41), (.11, .29, .71, .53))]
    return all(abs(complex(S.N(q.subs(p)))) < 1e-9 for p in pts)


a, b, c, d, e, k, m, n, r, s = S.Rational(1, 3), S.Rational(5, 4), S.Rational(1, 7), S.Rational(9, 8), S.Rational(1, 5), S.Rational(7, 6), S.Rational(3, 2), S.Rational(2, 5), S.Integer(2), S.Rational(1, 2)
P_ = S.pi
DEFAULT = dict(a=a, b=b, c=c, d=d, e=e, k=k, m=m, n=n, r=r, s=s, i=S.Integer(2), j=S.Integer(3), l=S.Integer(3), o=S.Integer(1), p=S.Rational(3, 4), q=S.Rational(4, 3),
               x=x, y=y, z=z, t=t, pi=P_, f=2 + x + x * y + z * x + t * y, g=3 + x ** 2 + y * z + t, h=1 + x * y * z + x + t * z, u=1 + x * y, v=2 + x ** 2 + t, w=3 + z * y,
               F=1 + x, G=x ** 2, H=x, P=x * y + y ** 2, Q=x ** 2 * y + 1, R=x, U=x, **{A + str(i): q for A, qs in zip("FGH", ((x * y, y * z + x, z * x + y ** 2), (y ** 2, x * z, x + y), (z, x, y))) for i, q in zip((1, 2, 3), qs)})
bump = S.sin(P_ * x) * S.sin(P_ * y)
unit = dict(a=S.Integer(0), b=S.Integer(1), c=S.Integer(0), d=S.Integer(1), e=S.Integer(0), k=S.Integer(1))
psi = (x * (1 - x) * y * (1 - y)) ** 2
flow = dict(unit, u=S.diff(psi, y), v=-S.diff(psi, x), w=S.Integer(0))
flow3 = dict(flow, u=flow["u"] * z * (1 - z), v=flow["v"] * z * (1 - z))
TG = dict(u=S.cos(x) * S.sin(y) * S.exp(-2 * n * t), v=-S.sin(x) * S.cos(y) * S.exp(-2 * n * t), p=-(S.cos(2 * x) + S.cos(2 * y)) / 4 * S.exp(-4 * n * t), w=S.Integer(0))
rest = dict(unit, u=S.Integer(0), v=S.Integer(0), w=S.Integer(0), p=t + 1)
ends = lambda lo, hi, **o: dict(o, a=S.sympify(lo), b=S.sympify(hi))
EXAMPLES = {
    "아크사인의 미분": dict(f=S.asin(x)), "아크코사인의 미분": dict(f=S.acos(x)), "아크탄젠트의 미분": dict(f=S.atan(x)), "역함수로서의 로그의 미분": dict(f=S.log(x)),
    "원의 접선의 기울기(음함수 미분)": dict(f=S.sqrt(4 - x ** 2)), "타원의 접선의 기울기(음함수 미분)": dict(a=S.Integer(3), b=S.Integer(2), f=2 * S.sqrt(1 - x ** 2 / 9)),
    "쌍곡선 xy = c의 접선의 기울기": dict(f=c / x), "지수 성장 방정식의 풀이는 하나뿐": dict(f=3 * S.exp(k * x)), "단진동의 에너지 보존": dict(f=S.sin(k * x) + 2 * S.cos(k * x)),
    "일계 선형 미분방정식의 적분인자": dict(g=x, q=S.Integer(1), f=1 + S.exp(-x)), "변수분리형 미분방정식": dict(f=S.sqrt(x ** 2 + 1)),
    "베르누이 미분방정식의 치환": dict(p=S.Integer(0), q=S.Integer(1), f=1 / (3 - x)), "론스키 행렬식(아벨의 항등식)": dict(p=S.Integer(3), q=S.Integer(2), f=S.exp(-x), g=S.exp(-2 * x)),
    "에너지 보존(퍼텐셜 안의 운동)": dict(k=S.Integer(4), m=S.Integer(1), f=S.sin(2 * x)), "각운동량 보존(중심력)": dict(h=S.Integer(1), f=S.sin(x), g=S.cos(x)),
    "벨트라미 항등식(최소작용의 첫 적분)": dict(f=P_ / 2), "자유낙하": dict(h=5 + 3 * x + x ** 2, g=S.Integer(2)),
    "양 끝에서 0인 함수의 부분적분": ends(0, 1, f=S.sin(P_ * x)), "양 끝에서 0인 함수의 에너지": ends(0, 1, f=S.sin(P_ * x)),
    "원뿔의 부피(적분으로)": ends(0, k), "사각뿔의 부피(적분으로)": ends(0, k), "포물면체의 부피": ends(0, k), "구의 부피(적분으로)": ends(-r, r), "반구의 부피(적분으로)": ends(0, r),
    "구의 겉넓이를 쌓은 부피": ends(0, r), "원의 둘레를 쌓은 넓이": ends(0, r), "사인 한 봉우리의 넓이": ends(0, P_), "홀함수 x³의 대칭 구간 적분은 0": ends(-r, r), "등가속도 운동의 이동 거리": ends(0, t),
    **{q: ends(0, 2 * P_) for q in ("사인 한 주기의 적분은 0", "코사인 한 주기의 적분은 0", "사인 제곱의 한 주기 적분", "코사인 제곱의 한 주기 적분", "사인과 코사인은 한 주기에서 직교한다")},
    **{q: dict(f=S.exp(x) * S.cos(y), g=S.exp(x) * S.sin(y)) for q in ("코시–리만 방정식이면 실수부는 조화함수", "코시–리만 방정식이면 허수부는 조화함수", "코시–리만 방정식이면 두 기울기는 수직")},
    **{q: dict(unit, f=x * (1 - x) * y * (1 - y), g=x ** 2 * (1 - x) * y * (1 - y)) for q in ("그린 제1 항등식(벽에서 0)", "그린 제2 항등식(벽에서 0)", "디리클레 에너지(벽에서 0)")},
    "벽에서 0인 벡터장의 발산의 적분은 0": dict(unit, P=x * (1 - x) * y, Q=y * (1 - y) * x), "질량 보존(벽을 지나지 않는 흐름)": dict(unit, P=flow["u"], Q=flow["v"], g=S.Integer(3)),
    "열방정식의 에너지 감소": dict(unit, k=S.Integer(1), f=bump * S.exp(-2 * P_ ** 2 * t)), "파동방정식의 에너지 보존": dict(unit, f=S.sin(P_ * x) * S.cos(P_ * t), g=-P_ * S.sin(P_ * x) * S.sin(P_ * t)),
    "평행 흐름에서 대류 항은 사라진다": dict(u=y ** 2 + z, v=S.Integer(0), w=S.Integer(0)), "부피가 보존되는 흐름의 대류 항의 발산 꼴": dict(u=x * y, v=x - y ** 2, w=y * z + x),
    "베르누이 정리(정상 흐름, 끈적임 없음)": dict(u=-y, v=x, w=S.Integer(0), p=(x ** 2 + y ** 2) / 2), "흐름 함수로 쓴 2차원 소용돌이": dict(f=x ** 2 * y, u=x ** 2, v=-2 * x * y),
    "엔스트로피의 국소 균형식(2차원)": dict(u=y, v=S.Integer(0), g=y),
    **{q: TG for q in ("테일러–그린 소용돌이(x 방향 식)", "테일러–그린 소용돌이(y 방향 식)", "테일러–그린 소용돌이는 부피를 보존한다", "나비에–스토크스 방정식의 회전 꼴", "압력의 푸아송 방정식(2차원)",
                       "압력의 푸아송 방정식(3차원)", "2차원 소용돌이 방정식", "3차원 소용돌이 방정식", "에너지의 국소 균형식(3차원)")},
    "ABC 흐름은 소용돌이 벡터와 나란하다(벨트라미 흐름)": dict(u=a * S.sin(z) + c * S.cos(y), v=b * S.sin(x) + a * S.cos(z), w=c * S.sin(y) + b * S.cos(x)),
    "ABC 흐름은 3차원 나비에–스토크스 방정식의 풀이": {q: w_ * S.exp(-n * t) for q, w_ in dict(u=a * S.sin(z) + c * S.cos(y), v=b * S.sin(x) + a * S.cos(z), w=c * S.sin(y) + b * S.cos(x)).items()},
    **{q: flow for q in ("벽 안에서 대류 항은 에너지를 바꾸지 않는다(2차원)", "소용돌이 벡터의 크기와 속도 기울기의 적분은 같다(2차원)")}, "두 풀이의 차이에 대한 대류 항의 소거(유일성 증명의 핵심)": dict(flow, f=x, g=x * y),
    **{q: flow3 for q in ("벽 안에서 압력은 일을 하지 않는다(3차원)", "벽 안에서 끈적임은 에너지를 줄인다(3차원)", "벽 안에서 대류 항은 에너지를 바꾸지 않는다(3차원)")},
    # known only for still fluid here: no closed formula for a moving flow between walls
    "2차원 나비에–스토크스 방정식의 에너지 등식": rest, "3차원 나비에–스토크스 방정식의 에너지 등식": rest,
}
POSITIVE_ENDS = dict(f=2 + x + x * y, k=S.Rational(3, 2))


def calculus(th):
    """(conditions met?, claim true?) for one concrete choice of functions."""
    env = {**DEFAULT, **EXAMPLES.get(th.name, {})}
    hy = [l - r for _, l, r in th.hyps] + [of_atom(a_) - r_ for _, a_, r_ in th.rewrite]
    for kd, q in {s_ for j in range(len(th.goals)) for s_ in sides(th, j)}:
        u = ev(q, env)
        if kd.startswith("Const"): ok = zero(S.diff(u, {"": x, "x": x, "y": y, "z": z, "t": t}[kd[5:]]))
        else: ok = all(holds(kd, complex(S.N(u.subs({x: a_, y: b_, z: c_, t: d_})))) for a_, b_, c_, d_ in ((.31, .47, .59, .23), (.62, .83, .37, .41)))
        if not ok: raise ValueError(f"{th.name}: assumed {kd} {q}")
    return all(zero(ev(h, env)) for h in hy), all(zero(ev(l, env) - ev(r_, env)) for _, l, r_, *_ in th.goals)


def sequence(th, rng):
    """Run the recursion for a few steps and test the claim each time."""
    env, ok = names(th.kind), True
    for _ in range(3):
        first, after = {}, {}
        for q in re.split(r",\s*(?=\w=)", th.states):
            v_, _, rr = q.strip().partition("=")
            start, _, nxt = rr.partition("->")
            first[v_.strip()], after[v_.strip()] = evaluate(start, env), evaluate(nxt, env)
        vals = {l: float(u) for l, u in zip("abcdefghijklmnopqrstuvwxyz", rng.uniform(.4, 1.7, 26))} | {"pi": math.pi}
        if th.hyps: vals["r"], vals["s"] = (1 + 5 ** .5) / 2, (1 - 5 ** .5) / 2
        assert all(abs(num(l - r_, vals)) < 1e-9 for _, l, r_ in th.hyps)
        st = {v_: num(q, vals) for v_, q in first.items()}
        assumed = {s_ for j, g in enumerate(th.goals) if g[0] == "다음" for s_ in sides(th, j)}
        for _ in range(7):
            now = {**vals, **st}
            ok &= all(abs(num(l, now) - num(r_, now)) < 1e-7 * (1 + abs(num(l, now))) for l, r_ in equation(th.claim, env))
            st = {v_: num(q, now) for v_, q in after.items()}
            ok &= all(holds(kd, num(q, {**now, **{v_ + "'": u for v_, u in st.items()}})) for kd, q in assumed)
    return ok


def one(th):
    rng = np.random.default_rng(1)
    if th.states: return sequence(th, rng)
    if th.kind in ("calc", "vcalc", "ns"): return calculus(th) == (True, True)
    return bool(try_numbers([(l, r_) for _, l, r_, *_ in th.goals], [l - r_ for _, l, r_ in th.hyps], th.ne, rng,
                            list(dict.fromkeys(s_ for j in range(len(th.goals)) for s_ in sides(th, j)))))


def main():
    import multiprocessing as mp
    T = load()
    with mp.Pool() as pool: res = pool.map(one, T, chunksize=10)
    bad = [t_.name for t_, ok in zip(T, res) if not ok]
    print(f"{sum(res)}/{len(T)} claims are true in a concrete example that meets their conditions and everything the proof assumed;", "not:", bad)


if __name__ == "__main__": main()
