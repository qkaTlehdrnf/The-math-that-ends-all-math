"""Prove the round 1 test cases with the frozen rules and method, unchanged.

    python3 proofs/round1/run.py             # about a minute; writes results.json
                                             # and Round1Proofs.lean, then runs Lean
    python3 proofs/round1/run.py --no-lean   # search only

No hints. A case without a proof is unsolved, which does not mean false; whether
a proof passes is decided by the checking department, not here.
Made by the Claude agent of the proving department (증명부).
"""
import json
import os
import re
import subprocess
import sys
import time
from multiprocessing import Pool
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "1")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "proofs" / "method"), str(ROOT / "cases")]
from round1 import ATTEMPTS, AXIOMS, RULES, TOTAL, prove  # noqa: E402
import lean_export  # noqa: E402
from load import load, read  # noqa: E402
from terms import replace, show, subst  # noqa: E402

CASES = "round1/test.json"
# commit -> files that must still be exactly as they were in it
FROZEN = {"271f13b": ["rules/round1.py", "rules/Round1Rules.lean"],
          "12ad6ef": ["proofs/method/round1.py", "proofs/method/latent.pkl", "experiments"]}
LEAN = os.environ.get("LEAN", "/opt/lean/lean-4.22.0-linux/bin/lean")


def check_frozen():
    for commit, files in FROZEN.items():
        r = subprocess.run(["git", "-C", str(ROOT), "diff", "--stat", commit, "--", *files],
                           capture_output=True, text=True)
        if r.returncode or r.stdout:
            sys.exit(f"changed since {commit}:\n{r.stdout}{r.stderr}")
        print(f"unchanged since {commit}: {', '.join(files)}")


def timed(problem):
    start = time.time()
    return prove(problem), round(time.time() - start, 2)


def readable(problem, proof):
    """The proof as a list of steps, each with the whole expression it reaches."""
    _, hyps, s, _ = problem
    table, t, out = {n: (l, r) for n, l, r in AXIOMS + RULES + hyps}, s, []
    for name, d, path, sub in proof:
        new = table[name][1 if d == "->" else 0]
        t = replace(t, path, subst(new, sub))
        out.append({"use": name, "direction": d, "path": path,
                    "with": {k: show(x) for k, x in sub.items()}, "gives": show(t)})
    return out


def write_lean(done, path):
    """Round1Rules.lean with its proofs, then one theorem per proof found."""
    lines = ["-- Written by proofs/round1/run.py (Claude agent, proving department, round 1).",
             "-- Do not edit by hand. Part 1 is a copy of rules/Round1Rules.lean: the axioms",
             "-- and the rules, each rule proved. Part 2 has the proofs of the test cases.", "",
             (ROOT / "rules" / "Round1Rules.lean").read_text(encoding="utf-8").rstrip(), "",
             "-- Part 2: test cases. The conditions of a case are arguments of its theorem."]
    for c, (_, hyps, s, t), proof in done:
        n = c["id"].replace("-", "_")
        eq = [f"{lean_export.lean(l)} = {lean_export.lean(r)}"
              for l, r in [(s, t)] + [(l, r) for _, l, r in hyps]]
        args = "".join(f" ({h} : {e})" for (h, _, _), e in zip(hyps, eq[1:]))
        lines += ["", f"-- {c['id']} {c['name_ko']}", f"theorem {n}{args} :\n    {eq[0]} :=",
                  f"  {lean_export.proof_term(s, proof, AXIOMS + RULES + hyps)}",
                  f"#print axioms {n}"]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_lean(path, names):
    r = subprocess.run([LEAN, str(path)], capture_output=True, text=True)
    text = path.read_text(encoding="utf-8")
    declared = re.findall(r"^axiom (\w+)", text, re.M)
    allowed = {n for n, _, _ in AXIOMS} | {"V", "R", "dot", "vadd", "vneg", "sadd", "sneg",
                                           "zero", "a", "b", "p"}
    used = {n: {x.strip() for x in a.split(",")} for n, a in re.findall(
        r"'(\w+)' depends on axioms: \[([^\]]*)\]", r.stdout)}
    if (r.returncode or r.stderr or "sorry" in r.stdout or set(declared) != allowed
            or not set(names) <= set(used) or any(not u <= allowed for u in used.values())):
        sys.exit(f"Lean did not accept the file:\n{r.stdout}{r.stderr}")
    print(f"Lean accepted {len(names)} theorems, using only the declared axioms")


def main():
    check_frozen()
    cases, problems = read(CASES), load(CASES)
    with Pool(4) as pool:
        found = pool.map(timed, problems, 1)
    out, done = [], []
    for c, p, (r, seconds) in zip(cases, problems, found):
        row = {"id": c["id"], "name_ko": c["name_ko"], "kind": c["kind"], "hints": [],
               "seconds": seconds, **{k: v for k, v in r.items() if k != "proof"},
               "steps": None, "proof": None}
        if r["solved"]:
            row.update(steps=len(r["proof"]), proof=readable(p, r["proof"]))
            done.append((c, p, r["proof"]))
            if c["kind"] == "false":
                print(f"!!! {c['id']} IS MARKED FALSE BUT A PROOF WAS FOUND !!!")
        out.append(row)
        print(c["id"], c["kind"], "proof found" if r["solved"] else "unsolved", r["method"],
              row["steps"], r["terms_made"], f"{seconds}s", r["rules_used"])
    (HERE / "results.json").write_text(json.dumps(
        {"rules_commit": "271f13b", "method_commit": "12ad6ef", "cases": CASES,
         "total_terms_allowed": TOTAL, "attempts": ATTEMPTS, "results": out},
        ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    print(f"{len(done)} of {len(cases)} have a proof")
    write_lean(done, HERE / "Round1Proofs.lean")
    if "--no-lean" not in sys.argv:
        run_lean(HERE / "Round1Proofs.lean", [c["id"].replace("-", "_") for c, _, _ in done])


if __name__ == "__main__":
    main()
