"""검증부(Claude 에이전트)의 1차 검사. 다른 부서의 파일은 읽기만 한다.

    python3 checks/round1/check.py      # 1분 안쪽

번역기와 읽기 프로그램을 새로 썼고 증명부, 규칙부의 코드는 부르지 않는다.
예외: 비교할 원본인 inner.AXIOMS와 rules/round1.py의 RULES 값은 불러온다.
Model.lean(모형 검사)과 check_output.txt를 이 폴더에 쓴다.
"""
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = os.environ.get("LEAN", "/opt/lean/lean-4.22.0-linux/bin/lean")
sys.path.insert(0, str(ROOT / "rules"))
from round1 import RULES  # noqa: E402
from inner import AXIOMS  # noqa: E402

log, bad = [], 0


def say(ok, text):
    global bad
    bad += not ok
    line = ("ok    " if ok else "FAIL  ") + text
    log.append(line)
    print(line)


def lean(text):
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "T.lean"
        f.write_text(text, encoding="utf-8")
        r = subprocess.run([LEAN, str(f)], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


# ---------- reading Lean statements ----------
NAME = {"sadd": "+", "sneg": "neg", "zero": "0"}


def sexp(text):
    toks = re.findall(r"[()=]|[^\s()=]+", text)

    def one(i):
        if toks[i] == "(":
            out, i = [], i + 1
            while toks[i] != ")":
                x, i = one(i)
                out.append(x)
            return (out[0] if len(out) == 1 else (out[0][0], *out[1:])), i + 1
        return (NAME.get(toks[i], toks[i]),), i + 1
    l, i = one(0)
    assert toks[i] == "=", text
    r, j = one(i + 1)
    assert j == len(toks), text
    return l, r


def blocks(text):
    """name -> (conditions [(name, l, r)], binder list, (l, r), proof)"""
    out = {}
    for m in re.finditer(r"^theorem (\w+)(.*?) :=\n(.*?)\n#print axioms \1$", text, re.M | re.S):
        name, head, proof = m.groups()
        hyps = re.findall(r"\((H\d+) : (.*?)\)(?= \(H|\s*:\s)", head)
        concl = head[head.rindex(" :") + 2:].strip()
        if not hyps:
            concl = head.split(":", 1)[1].strip()
        bind, q = [], re.match(r"∀ (.*), (?=\()", concl)
        if q:
            for part in q[1].split(", ∀ "):
                vs, kind = part.split(" : ")
                bind += [(v, kind) for v in vs.split()]
            concl = concl[q.end():]
        out[name] = ([(h, *sexp(e)) for h, e in hyps], bind, sexp(concl), proof.strip())
    return out


def closed(t):
    """JSON or tuple term -> tuple; a variable "x" becomes ("x",)."""
    return (t,) if isinstance(t, str) else (t[0], *map(closed, t[1:]))


# ---------- reading the symbols of the cases, such as |a−b|² + |b|² ----------
def symbols(text):
    toks = re.findall(r"²|[|()·+−=,⇒]|\w", text)
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def eat(x):
        nonlocal pos
        assert peek() == x, (text, pos, x)
        pos += 1

    def atom():
        nonlocal pos
        if peek() == "(":
            eat("("); x = total(); eat(")")
            return x
        if peek() == "|":
            eat("|"); x = total(); eat("|"); eat("²")
            return "s", ("dot", x[1], x[1])
        if peek() == "−":
            eat("−"); k, x = prod()
            return k, ("vneg" if k == "v" else "neg", x)
        x = toks[pos]; pos += 1
        return ("s" if x in "0xyz" else "v"), (x,)

    def prod():
        k, x = atom()
        while peek() == "·":
            eat("·"); k2, y = atom()
            assert k == k2 == "v", text
            k, x = "s", ("dot", x, y)
        return k, x

    def total():
        k, x = prod()
        while peek() in ("+", "−"):
            minus = peek() == "−"
            eat(peek()); k2, y = prod()
            assert k == k2, text
            v = k == "v"
            x = ("vadd" if v else "+", x, ("vneg" if v else "neg", y) if minus else y)
        return k, x

    def eq():
        k, l = total(); eat("="); k2, r = total()
        assert k == k2, text
        return l, r
    eqs = [eq()]
    while peek() == ",":
        eat(","); eqs.append(eq())
    if peek() == "⇒":
        eat("⇒"); last = eq()
    else:
        last = eqs.pop()
    assert pos == len(toks), text
    return eqs, last


# ---------- writing Lean ----------
def w(t):
    n = {"+": "sadd", "neg": "sneg", "0": "zero"}.get(t[0], t[0])
    return n if len(t) == 1 else f"({n} {' '.join(map(w, t[1:]))})"


def prop(hyps, l, r):
    return " → ".join([f"{w(x)} = {w(y)}" for x, y in hyps] + [f"{w(l)} = {w(r)}"])


# ---------- numbers: vectors with three whole-number coordinates ----------
def val(t, env):
    f, xs = t[0], [val(x, env) for x in t[1:]]
    if f == "dot":
        return sum(x * y for x, y in zip(*xs))
    if f == "vadd":
        return tuple(x + y for x, y in zip(*xs))
    if f == "vneg":
        return tuple(-x for x in xs[0])
    return {"+": lambda: xs[0] + xs[1], "neg": lambda: -xs[0], "0": lambda: 0}.get(
        f, lambda: env[f])()


VECS = sorted(itertools.product((0, 1, -1), repeat=3), key=lambda v: sum(map(abs, v)))


def counterexample(hyps, l, r):
    """Small vectors (and numbers) that break the statement; no zero vector if possible."""
    names = sorted(set(re.findall(r"'([abpuvwxyz])'", repr((hyps, l, r)))) | (set() if "u" in repr(l) or "x" in repr(l) else set("abp")))
    options = [(1, 2) if n in "xyz" else VECS[1:19] for n in names]
    zero = [VECS[:19] for n in names if n not in "xyz"]
    for vs in itertools.chain(itertools.product(*options), itertools.product(*zero)
                              if len(zero) == len(names) else ()):
        env = dict(zip(names, vs))
        if all(val(x, env) == val(y, env) for x, y in hyps) and val(l, env) != val(r, env):
            return vs
    return None


# why each axiom holds for whole-number vectors
WORLD = {"D1": "by intro u v w; simp only [dot, vadd, sadd, Int.add_mul]; ac_rfl",
         "D2": "by intro u v; simp only [dot, Int.mul_comm]",
         "D3": "by intro u v; simp only [dot, vneg, sneg, Int.neg_mul, Int.neg_add]",
         "S1": "Int.add_assoc", "S2": "Int.add_comm", "S3": "Int.add_zero", "S4": "Int.add_right_neg"}


def main():
    rules_text = (ROOT / "rules/Round1Rules.lean").read_text(encoding="utf-8")
    proofs_text = (ROOT / "proofs/round1/Round1Proofs.lean").read_text(encoding="utf-8")
    cases = json.loads((ROOT / "cases/round1/test.json").read_text(encoding="utf-8"))
    results = json.loads((ROOT / "proofs/round1/results.json").read_text(encoding="utf-8"))["results"]
    print(subprocess.run([LEAN, "--version"], capture_output=True, text=True).stdout.strip())

    # 1. Lean and axioms
    symbols_decl = {"V", "R", "dot", "vadd", "vneg", "sadd", "sneg", "zero", "a", "b", "p"}
    seven = {n for n, _, _ in AXIOMS}
    for label, text in (("Round1Rules.lean", rules_text), ("Round1Proofs.lean", proofs_text)):
        code, out = lean(text)
        used = {n: set(re.split(r",\s*", a.strip())) for n, a in
                re.findall(r"'(\w+)' depends on axioms: \[([^\]]*)\]", out)}
        words = re.findall(r"sorry|native_decide|unsafe|opaque|macro|syntax|notation|elab|set_option|"
                           r"implemented_by|extern|import|instance|\bdef\b|\babbrev\b", text)
        say(code == 0 and "error" not in out and "warning" not in out, f"{label}: Lean exit {code}, no warning")
        say(not words, f"{label}: no sorry, native_decide or other suspicious word {words}")
        decl = dict(re.findall(r"^axiom (\w+) : (.*)$", text, re.M))
        say(set(decl) == symbols_decl | seven, f"{label}: declares exactly 11 symbols and 7 axioms")
        kinds = {"u": "V", "v": "V", "w": "V", "x": "R", "y": "R", "z": "R"}
        for n, l, r in AXIOMS:
            q = re.match(r"∀ (.*) : (\w), (.*)$", decl[n])
            say(sexp(q[3]) == (closed(l), closed(r)) and all(kinds[v] == q[2] for v in q[1].split()),
                f"{label}: axiom {n} is the one in inner.py")
        thms = set(re.findall(r"^theorem (\w+)", text, re.M))
        say(set(used) == thms and all(u <= symbols_decl | seven for u in used.values()),
            f"{label}: {len(thms)} theorems use only declared axioms")
        if "Proofs" in label:
            for n in [r[0] for r in RULES] + sorted(t for t in thms if t.startswith("R1_")):
                print(f"      {n}: {' '.join(sorted(used[n] & seven))}")
                log.append(f"      {n}: {' '.join(sorted(used[n] & seven))}")
    say(rules_text.strip() in proofs_text, "the proof file contains Round1Rules.lean unchanged")

    # 2. statements
    thm, old = blocks(proofs_text), blocks(rules_text)
    for n, l, r in RULES:
        ok = all(b[n][2] == (closed(l), closed(r)) and not b[n][0]
                 and {v for v, _ in b[n][1]} == set(re.findall(r"'([uvwxyz])'", repr((l, r))))
                 and all((k == "V") == (v in "uvw") for v, k in b[n][1]) for b in (thm, old))
        say(ok, f"{n}: the Lean statement is the one in rules/round1.py")
    table = re.findall(r"^\| `([A-Z]\w+)` \| (.*?) \| ", (ROOT / "rules/round1.md").read_text(encoding="utf-8"), re.M)
    table = [x for x in table if x[0] in {r[0] for r in RULES}]  # skip the SLACK table
    for n, text in table:
        hy, (l, r) = symbols(text.replace("\\", ""))
        say(thm[n][2] == (l, r) and not hy, f"{n}: same as the formula in rules/round1.md: {text}")
    say(len(table) == 6, "6 formulas in rules/round1.md")
    by = {c["id"].replace("-", "_"): c for c in cases}
    for c in cases:
        want = [(closed(l), closed(r)) for _, l, r in c["hyps"]], (closed(c["lhs"]), closed(c["rhs"]))
        say(symbols(c["symbols"]) == want, f"{c['id']}: `symbols` and the JSON terms agree")
    md = dict(re.findall(r"^\| (T\d\d) \| .*? \| (.*?) \| (?:맞음|틀림)",
                         (ROOT / "cases/round1/test.md").read_text(encoding="utf-8"), re.M))
    say(len(md) == 20 and all(md[c["id"][3:]].replace("&#124;", "|") == c["symbols"] for c in cases),
        "test.md shows the same 20 formulas")
    proved = [n for n in thm if n.startswith("R1_")]
    for n in proved:
        c, (hyps, bind, concl, _) = by[n], thm[n]
        say(hyps == [(h, closed(l), closed(r)) for h, l, r in c["hyps"]] and not bind
            and concl == (closed(c["lhs"]), closed(c["rhs"])), f"{n}: the Lean statement is the one in test.json")
    solved = [r["id"].replace("-", "_") for r in results if r["solved"]]
    say(solved == proved, f"results.json claims exactly the Lean theorems: {proved}")
    say([(r["id"], r["kind"]) for r in results] == [(c["id"], c["kind"]) for c in cases],
        "results.json has the same 20 cases and true/false marks")
    say(all(by[n]["kind"] == "true" for n in proved), "no case marked false is claimed")

    # proofs that rest, directly or through another equation, on a hinted derivation
    hinted = {d["name"] for d in json.loads((ROOT / "rules/derivations_round1.json").read_text(
        encoding="utf-8")) if d["hint"]}
    rests = {}
    for n in thm:  # each proof only uses equations above it
        direct = {m for m in rests if re.search(rf"(?<!\w){m}(?!\w)", thm[n][3])}
        rests[n] = direct.union(*(rests[m] for m in direct))
    line = f"      hinted derivations: {sorted(hinted)}; rest on them: {[n for n in thm if rests[n] & hinted]}"
    print(line)
    log.append(line)

    # 3. damage. Everything above the damaged theorem stays; Lean must report an error.
    def try_damage(label, text, truth):
        assert text != proofs_text, label
        code, out = lean(text)
        say(code != 0 and "error" in out, f"rejected: {label} | {truth}")

    def head(n):
        return re.search(rf"^theorem {n}\b.*?(?=:=\n)", proofs_text, re.M | re.S)[0]

    def truth(hyps, l, r):
        ce = counterexample(hyps, l, r)
        return f"false, e.g. for {ce}" if ce else "not shown false"

    wrong = []  # dropped conditions that matter, shown false in Model.lean too
    for n in proved:
        hyps, _, (l, r), _ = thm[n]
        pairs = [(x, y) for _, x, y in hyps]
        for i, (h, x, y) in enumerate(hyps):
            rest = pairs[:i] + pairs[i + 1:]
            new = head(n).replace(f" ({h} : {w(x)} = {w(y)})", "")
            try_damage(f"{n} without {h}", proofs_text.replace(head(n), new), truth(rest, l, r))
            wrong.append((f"{n}_without_{h}", rest, l, r))
        for label, l2, r2 in (("right side + right side", l, ("+", r, r)), ("right side negated", l, ("neg", r)),
                              ("right side replaced by |a|²", l, ("dot", ("a",), ("a",)))):
            if r == ("0",) and "|a|²" not in label:
                continue  # 0 + 0 and -0 are still 0
            new = head(n).replace(f"{w(l)} = {w(r)}", f"{w(l2)} = {w(r2)}")
            try_damage(f"{n}, {label}", proofs_text.replace(head(n), new), truth(pairs, l2, r2))
    for n, l, r in RULES:
        l, r = closed(l), closed(r)
        new = head(n).replace(f"{w(l)} = {w(r)}", f"{w(l)} = {w(('neg', r))}" if r != ("0",)
                              else f"{w(l)} = (dot a a)")
        try_damage(f"{n}, right side changed", proofs_text.replace(head(n), new), 
                   truth([], l, ("neg", r) if r != ("0",) else ("dot", ("a",), ("a",))))
    # damaged proofs: cut out one step (Eq.trans A B -> A), or use another axiom
    for n in proved + [r[0] for r in RULES]:
        pr = thm[n][3]
        for i, (x, y) in enumerate((("S2", "S1"), ("D2", "D3"), ("S4", "S3"), ("SQ_SUB", "SQ_ADD"),
                                    ("SUM_DIFF", "SQ_SUB"), ("Eq.symm ", ""))):
            if re.search(rf"(?<!\w){re.escape(x)}(?!\w)", pr):
                cut = re.sub(rf"(?<!\w){re.escape(x)}(?!\w)", y, pr, count=1)
                try_damage(f"{n}, proof uses {y or 'no Eq.symm'} instead of {x}",
                           proofs_text.replace(pr, cut), "proof change")

    # 4. a concrete model, and the same proofs with the axioms turned into assumptions
    general = ["theorem general (V R : Type) (dot : V → V → R) (vadd : V → V → V) (vneg : V → V)",
               "    (sadd : R → R → R) (sneg : R → R) (zero : R)"]
    general += [f"    ({n} : {s})" for n, s in re.findall(r"^axiom ([DS]\d) : (.*)$", proofs_text, re.M)]
    stmts = [prop([(closed(l), closed(r)) for _, l, r in by[n]["hyps"]], closed(by[n]["lhs"]), closed(by[n]["rhs"]))
             for n in proved]
    general += ["    (a b p : V) :\n    " + " ∧\n    ".join(f"({s})" for s in stmts) + " := by"]
    for n in thm:
        general.append("  have " + head(n).split(" ", 1)[1].rstrip() + " :=\n    " + thm[n][3])
    general.append(f"  exact ⟨{', '.join(proved)}⟩")
    text = ["-- Written by checks/round1/check.py (Claude agent, checking department).",
            "-- 1. The proofs of Round1Proofs.lean again, word for word, with every axiom turned into",
            "--    an assumption. No `axiom` is left, and a, b, p are arbitrary vectors.",
            "-- 2. The assumptions hold for ordinary vectors with three whole-number coordinates,",
            "--    so the seven axioms do not contradict each other.",
            "-- 3. In that world the false cases, and the proved ones without a condition, fail,",
            "--    so no proof of them from the seven axioms can exist.", "", *general, "#print axioms general", "",
            "namespace Model", "abbrev V := Int × Int × Int", "abbrev R := Int",
            "def dot (u v : V) : R := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2",
            "def vadd (u v : V) : V := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)",
            "def vneg (u : V) : V := (-u.1, -u.2.1, -u.2.2)",
            "def sadd (x y : R) : R := x + y", "def sneg (x : R) : R := -x", "def zero : R := 0", ""]
    for n, s in re.findall(r"^axiom ([DS]\d) : (.*)$", proofs_text, re.M):
        text.append(f"theorem {n} : {s} :=\n  {WORLD[n]}")
    text += ["", "-- the proved cases, for all vectors with whole-number coordinates",
             "theorem cases (a b p : V) :\n    " + " ∧\n    ".join(f"({s})" for s in stmts) + " :=",
             "  general V R dot vadd vneg sadd sneg zero D1 D2 D3 S1 S2 S3 S4 a b p", "#print axioms cases", ""]
    false = [(c["id"].replace("-", "_") + "_false", [(closed(l), closed(r)) for _, l, r in c["hyps"]],
              closed(c["lhs"]), closed(c["rhs"])) for c in cases if c["kind"] == "false"]
    for name, hyps, l, r in false + wrong:
        ce = counterexample(hyps, l, r)
        say(ce is not None, f"{name}: counterexample a,b,p = {ce}")
        if ce is None:
            continue
        a, b, p = ce
        text += [f"theorem {name} : ¬ ∀ a b p : V, {prop(hyps, l, r)} := by",
                 f"  intro h; exact absurd (h {a} {b} {p}{' (by decide)' * len(hyps)}) (by decide)",
                 f"#print axioms {name}"]
    text += ["end Model"]
    (HERE / "Model.lean").write_text("\n".join(text) + "\n", encoding="utf-8")
    code, out = lean("\n".join(text) + "\n")
    print(out)
    log.append(out)
    std = {"propext", "Classical.choice", "Quot.sound"}
    used = [set(re.split(r",\s*", a)) for a in re.findall(r"depends on axioms: \[([^\]]*)\]", out)]
    say(code == 0 and "error" not in out and "sorry" not in out and all(u <= std for u in used),
        "Model.lean accepted; only Lean's own standard axioms at most")
    print(f"{bad} problems")
    (HERE / "check_output.txt").write_text("\n".join(log + [f"{bad} problems"]) + "\n", encoding="utf-8")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
