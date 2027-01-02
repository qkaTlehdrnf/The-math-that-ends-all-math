"""Derive every round 1 rule from the axioms and check it with Lean.

    python3 rules/derive.py     writes derivations_round1.json, Round1Rules.lean

Each equation may use the axioms and the equations proved before it, never
itself or a later one. Made by the Claude agent of the rules department (규칙부).
"""
import json
import os
import re
import subprocess
from pathlib import Path

from measure import AXIOMS, HERE, check_proof, sketch_search
import lean_export
from inner import add, neg
from round1 import LEMMAS, RULES
from terms import show

LEAN = os.environ.get("LEAN", "/opt/lean/lean-4.22.0-linux/bin/lean")
# proof order; the order of RULES itself is kept
ORDER = ["NEG_ZERO", "CANCEL", "NEG_NEG", "SUM_NEG", "NEG_ADD", "RIGHT_ADD", "RIGHT_NEG",
         "SQ_ADD", "SQ_SUB", "SUM_DIFF", "TWICE_DOT"]
BUDGET = 60_000
# hints: middle terms chosen by hand. The search still has to fill every gap.
S, N = add("x", "y"), add(neg("x"), neg("y"))
VIA = {"NEG_ADD": [add(neg(S), add(S, N))]}


def between(s, t, known):
    made = 0
    for slack in (9, 16):
        sketch_search.SLACK = slack
        part, m = sketch_search.search(s, t, list(known), BUDGET)
        made += m
        if part is not None:
            break
    return part, slack, made


def derive():
    eqs, known, out = {r[0]: r for r in LEMMAS + RULES}, [], []
    assert sorted(eqs) == sorted(ORDER)
    for n in ORDER:
        _, s, t = eqs[n]
        stops, proof, made = [s, *VIA.get(n, []), t], [], 0
        for a, b in zip(stops, stops[1:]):
            part, slack, m = between(a, b, known)
            assert part is not None, f"{n}: no proof found"
            proof, made = proof + part, made + m
        assert check_proof(s, t, proof, AXIOMS + known), n
        print(f"{n}: {len(proof)} steps, {made} terms (slack {slack})"
              f"{', hint used' if n in VIA else ''} |",
              " ".join(st[0] + st[1] for st in proof))
        out.append((n, s, t, proof, list(known)))
        known.append(eqs[n])
    return out


def statement(n, l, r):
    return lean_export.decl(n, l, r).split(" : ", 1)[1]


def write_lean(found, path):
    text = lean_export.HEADER.replace(
        "lean_export.py (Claude agent, experiment 5)",
        "rules/derive.py (Claude agent, rules department, round 1)")
    lines = [text] + [lean_export.decl(*a) for a in AXIOMS] + [""]
    for n, s, t, proof, known in found:
        vs = lean_export.rvars(s, t)
        fun = f"fun {' '.join(vs)} => " if vs else ""
        lines += [f"theorem {n} : {statement(n, s, t)} :=",
                  f"  {fun}{lean_export.proof_term(s, proof, AXIOMS + known)}",
                  f"#print axioms {n}", ""]
    path.write_text("\n".join(lines))


def run_lean(path, names):
    r = subprocess.run([LEAN, str(path)], capture_output=True, text=True)
    allowed = set(re.findall(r"^axiom (\w+)", path.read_text(), re.M))
    used = {n: {x.strip() for x in a.split(",")} for n, a in re.findall(
        r"'(\w+)' depends on axioms: \[([^\]]*)\]", r.stdout)}
    assert r.returncode == 0, r.stdout + r.stderr
    assert "sorry" not in r.stdout and set(used) == set(names), r.stdout
    assert all(u <= allowed for u in used.values()), used
    print(subprocess.run([LEAN, "--version"], capture_output=True, text=True).stdout.strip())
    print(f"Lean accepted {len(used)} equations; only the declared axioms are used")


if __name__ == "__main__":
    found = derive()
    (HERE / "derivations_round1.json").write_text(json.dumps(
        [{"name": n, "hint": [show(x) for x in VIA.get(n, [])], "lhs": show(s), "rhs": show(t),
          "steps": [{"use": st[0], "direction": st[1], "path": st[2],
                     "with": {k: show(x) for k, x in st[3].items()}} for st in p]}
         for n, s, t, p, _ in found], indent=1) + "\n")
    write_lean(found, HERE / "Round1Rules.lean")
    run_lean(HERE / "Round1Rules.lean", ORDER)
