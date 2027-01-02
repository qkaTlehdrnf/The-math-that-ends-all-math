"""Try the practice cases with and without the rules of round 1.

    python3 rules/measure.py baseline         axioms only
    python3 rules/measure.py rules [SLACK]     axioms + RULES
    python3 rules/measure.py slack SLACK       axioms only, another size limit
    python3 rules/measure.py drop [SLACK]      leave out one rule at a time
    python3 rules/measure.py only [SLACK]      one rule at a time

Practice performance only: the rules were made while looking at these cases.
Made by the Claude agent of the rules department (규칙부).
"""
import json
import sys
import time
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "cases")] + [
    str(HERE.parent / "experiments" / d)
    for d in ("diffusion_sketch", "docking", "famous_theorems", "equational")]
import search as plain  # noqa: E402
import sketch_search  # noqa: E402
from inner import AXIOMS, CONSTS, use_types  # noqa: E402
from load import problem, read  # noqa: E402
from terms import check_proof, size  # noqa: E402

use_types()
BUDGET = 20_000


def solve(case, extra, slack, method):
    """(steps or None, terms made, seconds, rule names used)"""
    _, hyps, s, t = problem(case)
    hyps, t0 = list(extra) + hyps, time.time()
    if method == "two-way":
        proof, made = plain.two_way(s, t, AXIOMS + hyps, CONSTS,
                                    max(size(s), size(t)) + slack, BUDGET)
    else:
        sketch_search.SLACK = slack
        proof, made = sketch_search.search(s, t, hyps, BUDGET)
    assert proof is None or check_proof(s, t, proof, AXIOMS + hyps)
    names = {n for n, _, _ in extra}
    return (proof and len(proof), made, round(time.time() - t0, 1),
            sorted({st[0] for st in proof or []} & names))


def _job(j):
    return solve(*j)


def table(configs, methods=("two-way", "docking"), kinds=("true",)):
    """configs: list of (label, rules, slack)."""
    cases = [c for c in read("round1/practice.json") if c["kind"] in kinds]
    jobs = [(c, r, k, m) for _, r, k in configs for m in methods for c in cases]
    with Pool(4) as pool:
        res = iter(pool.map(_job, jobs, 1))
    out = []
    for label, _, k in configs:
        for m in methods:
            rows = {c["id"]: next(res) for c in cases}
            got = sum(r[0] is not None for r in rows.values())
            made = sum(r[1] for r in rows.values())
            print(f"\n{label} | slack {k} | {m}: {got}/{len(cases)}, {made} terms")
            print("  " + "  ".join(
                f"{i[3:]}:{'-' if n is None else n}/{c}" for i, (n, c, _, _) in rows.items()))
            used = {i[3:]: u for i, (_, _, _, u) in rows.items() if u}
            if used:
                print("  used", used)
            out.append({"config": label, "slack": k, "method": m,
                        "cases": {i: {"steps": n, "terms": c, "rules": u}
                                  for i, (n, c, _, u) in rows.items()}})
    return out


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode in ("baseline", "slack"):
        k = int(sys.argv[2]) if mode == "slack" else 6
        res = table([("axioms", [], k)])
    else:
        from round1 import RULES, SLACK
        k = int(sys.argv[2]) if len(sys.argv) > 2 else SLACK
        if mode == "rules":
            res = table([("rules", RULES, k)])
            print("\nfalse statements (must stay unproved):")
            table([("rules", RULES, k)], kinds=("false",))
        elif mode == "drop":
            res = table([("without " + r[0], [q for q in RULES if q != r], k) for r in RULES], ("docking",))
        else:
            res = table([("only " + r[0], [r], k) for r in RULES], ("docking",))
    if mode in ("baseline", "rules") and len(sys.argv) == 2:
        (HERE / f"practice_{mode}.json").write_text(
            json.dumps({"budget": BUDGET, "runs": res}, indent=1) + "\n")
