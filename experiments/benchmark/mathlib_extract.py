"""Pick benchmark theorems out of Mathlib's source by fixed rules.

python3 mathlib_extract.py <path to mathlib4>    # writes mathlib.json

Kept: every theorem or lemma under Mathlib/Algebra/Group whose statement
is an equation (or an iff of two equations, which gives two problems) in
*, / , inverse and 1, over one type with one of the classes below, and
whose hypotheses are such equations too. Nothing is dropped by hand.
Skipped: powers, other functions, inequalities, conditions like
"cancellative", and classes whose axioms are not all equations together
with theorems that would need them.
"""
import json
import re
import sys
from collections import Counter
from pathlib import Path

A = ["assoc"]
ONE = ["one_mul", "mul_one"]
CLASSES = {
    "Semigroup": A, "CommSemigroup": A + ["comm"], "MulOneClass": ONE,
    "Monoid": A + ONE, "CommMonoid": A + ONE + ["comm"],
    "InvolutiveInv": ["inv_inv"],
    "DivInvMonoid": A + ONE + ["div"], "DivInvOneMonoid": A + ONE + ["div", "inv_one"],
    "DivisionMonoid": A + ONE + ["div", "inv_inv", "inv_mul_rev"],
    "DivisionCommMonoid": A + ONE + ["div", "inv_inv", "inv_mul_rev", "comm"],
    "Group": A + ONE + ["div", "inv_mul"], "CommGroup": A + ONE + ["div", "inv_mul", "comm"],
}
# DivisionMonoid also has "a * b = 1 implies inverse a = b", a conditional
# axiom the engine cannot use, so its theorems with hypotheses are skipped.
CONDITIONAL = {"DivisionMonoid", "DivisionCommMonoid"}
TOKEN = re.compile(r"\s*(⁻¹|[A-Za-z_α-ωΑ-Ω][\w'₀-₉α-ω.]*|1|[()*/:])")


class Skip(Exception):
    pass


def parse(text, names, types):
    toks, i = [], 0
    text = text.strip()
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m:
            raise Skip("other symbols")
        toks.append(m.group(1))
        i = m.end()
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def atom():
        nonlocal pos
        t = peek()
        pos += 1
        if t == "(":
            e = expr()
            if peek() == ":":                # type ascription such as (1 : G)
                pos += 1
                if peek() not in types:
                    raise Skip("other symbols")
                pos += 1
            if peek() != ")":
                raise Skip("other symbols")
            pos += 1
        elif t == "1":
            e = ["1"]
        elif t in names:
            e = [t]
        else:
            raise Skip("other symbols")
        while peek() == "⁻¹":
            pos += 1
            e = ["i", e]
        return e

    def expr():
        nonlocal pos
        e = atom()
        while peek() in ("*", "/"):
            op = toks[pos]
            pos += 1
            e = [op, e, atom()]
        return e
    e = expr()
    if pos != len(toks):
        raise Skip("other symbols")
    return e


def split_top(text, sep):
    depth, out, last, i = 0, [], 0, 0
    while i < len(text):
        c = text[i]
        depth += c in "([{⦃"
        depth -= c in ")]}⦄"
        if depth == 0 and text.startswith(sep, i):
            out.append(text[last:i])
            last = i + len(sep)
            i = last
            continue
        i += 1
    return out + [text[last:]]


def equation(text, names, types):
    sides = split_top(text, "=")
    if len(sides) != 2 or any(c in text for c in "≠≤<>∧∨¬→↔∃∀"):
        raise Skip("not an equation")
    return [parse(x, names, types) for x in sides]


def binders(text):
    """Yields (bracket, content) for each top-level binder."""
    i = 0
    close = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    while i < len(text):
        if text[i] in close:
            depth, j = 0, i
            while True:
                depth += text[j] in close
                depth -= text[j] in close.values()
                j += 1
                if depth == 0:
                    break
            yield text[i], text[i + 1:j - 1]
            i = j
        elif text[i].isspace():
            i += 1
        else:
            raise Skip("other binders")


def read_scope(scope, blist, strict):
    classes, names, hyps = dict(scope[0]), dict(scope[1]), []
    for br, c in blist:
        if br == "[":
            m = re.fullmatch(r"(?:\w+ : )?(\w+) (\S+)", c.strip())
            if m:
                classes.setdefault(m.group(2), set())
                classes[m.group(2)] = classes[m.group(2)] | {m.group(1)}
            elif strict:
                raise Skip("other class conditions")
        elif ":" in c:
            left, right = c.split(":", 1)
            if re.fullmatch(r"\s*\S+\s*", right) and "=" not in right:
                for n in left.split():
                    names[n] = right.strip()
            else:
                hyps.append((left.strip(), right.strip()))
    return classes, names, hyps


def strip_comments(s):
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    return re.sub(r"--[^\n]*", " ", s)


def main(root):
    root = Path(root)
    skipped, out = Counter(), []
    for f in sorted((root / "Mathlib/Algebra/Group").rglob("*.lean")):
        src = strip_comments(f.read_text())
        stack = [({}, {})]
        for m in re.finditer(r"^(?:@\[[^\n]*\]\s*)*(?:(?:public|protected|private|noncomputable|nonrec) )*"
                             r"(section|namespace|end|variable|theorem|lemma)\b[ \t]*", src, re.M):
            kind, rest = m.group(1), src[m.end():]
            if kind in ("section", "namespace"):
                stack.append(stack[-1])
            elif kind == "end":
                if len(stack) > 1:
                    stack.pop()
            elif kind == "variable":
                block = re.split(r"\n\s*\n|\n(?=\S)", rest)[0]
                try:
                    c, n, _ = read_scope(stack[-1], binders(block.strip()), False)
                    stack[-1] = (c, n)
                except Skip:
                    pass
            else:
                head = re.split(r":=|\n\s*\|", rest)[0]
                name = head.split()[0]
                body = head[len(name):] if not head.startswith(name + " ") else head[len(name) + 1:]
                try:
                    parts = split_top(body, ":")
                    if len(parts) < 2:
                        raise Skip("other symbols")
                    statement = ":".join(parts[1:]).strip()
                    classes, names, hyps = read_scope(stack[-1], binders(parts[0].strip()), True)
                    q = re.match(r"∀ ([^,:]+) : (\S+), (.*)", statement, re.S)
                    if q:
                        names.update({v: q.group(2) for v in q.group(1).split()})
                        statement = q.group(3)
                    halves = split_top(statement, "↔")
                    types = set(classes)
                    halves = [equation(h, names, types) for h in halves]
                    if len(halves) > 2:
                        raise Skip("not an equation")
                    hyps = [equation(h, names, types) for _, h in hyps]
                    used = set()

                    def walk(e):
                        if len(e) == 1 and e[0] != "1":
                            used.add(e[0])
                        for x in e[1:]:
                            walk(x)
                    for eq in halves + hyps:
                        for e in eq:
                            walk(e)
                    if used & set(classes):      # such as [Invertible a]
                        raise Skip("other class conditions")
                    ty = {names[v] for v in used}
                    if len(ty) != 1:
                        raise Skip("no variables or several types")
                    cls = classes.get(ty.pop(), set())
                    if len(cls) != 1 or not cls <= set(CLASSES):
                        raise Skip("class not equational or not covered")
                    cls = next(iter(cls))
                    if cls in CONDITIONAL and (hyps or len(halves) == 2):
                        raise Skip("needs a conditional axiom")
                except Skip as e:
                    skipped[str(e)] += 1
                    continue
                rel = str(f.relative_to(root))
                base = dict(name=name, file=rel, cls=cls)
                if len(halves) == 1:
                    out.append({**base, "hyps": hyps, "goal": halves[0]})
                else:
                    out.append({**base, "name": name + " (→)", "hyps": hyps + [halves[0]], "goal": halves[1]})
                    out.append({**base, "name": name + " (←)", "hyps": hyps + [halves[1]], "goal": halves[0]})
    Path(__file__).with_name("mathlib.json").write_text(json.dumps(out, ensure_ascii=False, indent=0))
    print(len(out), "problems from", len({(p['file'], p['name'].split(' ')[0]) for p in out}), "theorems")
    print(Counter(p["cls"] for p in out).most_common())
    print("with hypotheses:", sum(bool(p["hyps"]) for p in out))
    print("skipped:", skipped.most_common())


if __name__ == "__main__":
    main(sys.argv[1])
