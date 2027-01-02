"""The search method of round 1, fixed before any test case existed.

    from round1 import prove           # this folder; see load_rules for the name clash
    prove(problem)                     # problem = (name, hyps, lhs, rhs)
    python3 proofs/method/round1.py    # run it on the practice cases

One total budget of TOTAL terms per case. Attempts run in the order of ATTEMPTS
and stop at the first proof. An attempt may make up to `budget` terms; the last
one gets everything that is left. A proof found after the budget is not counted.
"Not solved" never means "false". Why this choice: round1.md.

latent.pkl is a copy of the 디퓨전팀 file of round 1 (experiments/diffusion_sketch
/data/latent.pkl, not in the repository), so that the method does not change when
that file is made again. No trained network is used.

Made by the Claude agent of the methodology team (방법론팀).
"""
import importlib.util
import json
import pickle
import sys
from functools import lru_cache
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "experiments" / "diffusion_sketch"))
import sketch_search  # noqa: E402
from problems import AXIOMS  # noqa: E402  (also puts experiments 2, 3, 5 on the path)
from terms import check_proof  # noqa: E402


def load_rules():
    """rules/round1.py, loaded by path because this file is called round1 too."""
    spec = importlib.util.spec_from_file_location("rules_round1", ROOT / "rules" / "round1.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


RULES, SLACK = load_rules().RULES, load_rules().SLACK
TOTAL = 20_000
# price: cost of a rule whose matched side is a bare variable (was 3).
# weight, near: how strongly the goal pulls (experiment 6's tuned.json, unchanged).
ATTEMPTS = [
    {"method": "goal", "price": 6, "weight": 10.0, "near": 0.5, "budget": 10_000},
    {"method": "docking", "price": 6, "weight": 0.0, "near": 1.0, "budget": 10_000},
]


@lru_cache(None)
def latent():
    with open(HERE / "latent.pkl", "rb") as f:
        return pickle.load(f)


def attempt(problem, setting, budget):
    """(proof or None, terms made)"""
    _, hyps, s, t = problem
    sketch_search.SLACK = SLACK
    prices = {**sketch_search.PRICES, 0: setting["price"]}
    guide = (latent(), np.zeros((1, 0, 64))) if setting["method"] == "goal" else (None, None)
    return sketch_search.search(s, t, RULES + list(hyps), budget, *guide,
                                setting["weight"], setting["near"], prices)


def prove(problem, attempts=ATTEMPTS, total=TOTAL):
    """dict(solved, method, proof, rules_used, terms_made, terms_total).
    terms_made is one (method, terms) per attempt that was run."""
    _, hyps, s, t = problem
    given, left, made_by = AXIOMS + RULES + list(hyps), total, []
    names = [n for n, _, _ in given]
    if len(set(names)) < len(names):
        raise ValueError("two rules share a name")
    method, proof = (None, None) if s != t else ("same", [])
    for i, a in enumerate(attempts if proof is None else []):
        budget = left if i == len(attempts) - 1 else min(a["budget"], left)
        if budget <= 0:
            break
        found, made = attempt(problem, a, budget)
        made_by.append((a["method"], made))
        left -= made
        if found is not None and made <= budget:
            method, proof = a["method"], found
            break
    if proof is not None and not check_proof(s, t, proof, given):
        raise AssertionError(f"check_proof rejected the result for {problem[0]}")
    used = {st[0] for st in proof or []}
    return {"solved": proof is not None, "method": method, "proof": proof,
            "rules_used": [n for n, _, _ in RULES if n in used],
            "terms_made": made_by, "terms_total": sum(m for _, m in made_by)}


def _both(job):
    return job[0], job[1][0], prove(job[1]), prove(job[1], ATTEMPTS[::-1])


if __name__ == "__main__":
    from multiprocessing import Pool
    sys.path.append(str(HERE))
    from compare import problems
    with Pool(4) as pool:
        res = pool.map(_both, problems(), 1)
    out = []
    for g in ("true", "false", "val", "fresh"):
        rows = [r for r in res if r[0] == g]
        for label, j in (("chosen order", 2), ("other order", 3)):
            n = np.array([r[j]["terms_total"] for r in rows])
            print(f"{g:6} {label}: {sum(r[j]['solved'] for r in rows)}/{len(rows)} solved, "
                  f"geo mean {np.exp(np.log(n + 1).mean()):.0f}, sum {n.sum()}")
        out += [{"group": g, "case": r[1], **{k: v for k, v in r[2].items() if k != "proof"},
                 "steps": None if r[2]["proof"] is None else len(r[2]["proof"])} for r in rows]
    for r in out:
        if r["group"] in ("true", "false"):
            print(r["case"], r["method"], r["steps"], r["terms_made"], r["rules_used"])
    (HERE / "round1_practice.json").write_text(
        "[\n" + ",\n".join(json.dumps(r, ensure_ascii=False) for r in out) + "\n]\n")
