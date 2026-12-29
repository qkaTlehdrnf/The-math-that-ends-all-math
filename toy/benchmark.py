"""Paired, deterministic proof-search diagnostics. Prints aggregate CSV."""
import argparse
import csv
import random
import sys
from collections import defaultdict
from statistics import median

from .logic import Problem, Rule, closure, verifies
from .search import POLICIES, solve

# (number of reachable atoms, number of rules per head) for each layer.
# A wide forward frontier, a wide backward frontier, and an intermediate case.
F, B, M = (20, 1), (4, 4), (12, 2)
FAMILIES = {
    "many_facts": [F] * 8,
    "many_alternatives": [B] * 8,
    "mixed": [M] * 8,
    "few_to_many": [B] * 4 + [F] * 4,
    "many_to_few": [F] * 4 + [B] * 4,
}
BUDGETS = (32, 64, 128, 256)
WIDTH = 24


def instances(family: str, seed: int) -> tuple[Problem, Problem]:
    """One reachable goal and one unreachable goal in the same shuffled DAG."""
    rng = random.Random(seed)
    layers = FAMILIES[family]
    ids = list(range(WIDTH * (len(layers) + 1)))
    rng.shuffle(ids)
    prev = ids[:WIDTH]
    live = prev[:layers[0][0]]
    facts = frozenset(live)
    rules = []
    for level, (n_live, n_rules) in enumerate(layers, 1):
        layer = ids[level * WIDTH:(level + 1) * WIDTH]
        for j, head in enumerate(layer):
            # Exactly one enabled derivation for a reachable head. All other
            # bodies require at least one unreachable atom in the last layer.
            seen = set()
            while len(seen) < n_rules:
                enabled = j < n_live and not seen
                body = tuple(rng.sample(live if enabled else prev, rng.choice((1, 2))))
                key = frozenset(body)
                if key in seen or (not enabled and key.issubset(live)):
                    continue
                rules.append(Rule(body, head))
                seen.add(key)
        prev, live = layer, layer[:n_live]
    rng.shuffle(rules)
    rules = tuple(rules)
    pos = Problem(facts, rules, rng.choice(live))
    neg = Problem(facts, rules, rng.choice(prev[len(live):]))
    return pos, neg


def random_instances(seed: int) -> tuple[Problem, Problem]:
    """No planted proof. Condition on both kinds of goal being available."""
    rng = random.Random(seed)
    for _ in range(100):
        ids = list(range(9 * WIDTH))
        rng.shuffle(ids)
        facts = frozenset(ids[:9])
        rules = []
        for level in range(1, 9):
            layer = ids[level * WIDTH:(level + 1) * WIDTH]
            for head in layer:
                seen = set()
                n = rng.randint(1, 3)
                while len(seen) < n:
                    # Edges can skip a level. A head may have several valid proofs.
                    first = max(level - 2, 0) if rng.random() < 0.5 else level - 1
                    pool = ids[first * WIDTH:level * WIDTH]
                    body = tuple(rng.sample(pool, rng.choice((1, 2, 2, 2))))
                    key = frozenset(body)
                    if key not in seen:
                        seen.add(key)
                        rules.append(Rule(body, head))
        rng.shuffle(rules)
        program = tuple(rules)
        known = closure(Problem(facts, program, layer[0]))
        live = [x for x in layer if x in known]
        dead = [x for x in layer if x not in known]
        if live and dead:
            return (Problem(facts, program, rng.choice(live)),
                    Problem(facts, program, rng.choice(dead)))
    raise RuntimeError(f"no mixed final layer for seed {seed}")


def run(count: int, start: int, suite="planted", trace=None):
    stats = defaultdict(list)
    if trace:
        trace.writerow(["family", "seed", "policy", "opened_pos", "proof_length", "opened_neg",
                        "prepass_pos", "prepass_neg"])
    families = list(FAMILIES) if suite == "planted" else ["random"]
    for family in families:
        for seed in range(start, start + count):
            pos, neg = (instances(family, seed) if suite == "planted"
                        else random_instances(seed))
            truth = closure(pos)
            if pos.goal not in truth or neg.goal in truth:
                raise ValueError(f"bad generation: {family} {seed}")
            for policy in POLICIES:
                yes = solve(pos, policy, max(BUDGETS))
                no = solve(neg, policy, max(BUDGETS))
                if yes.proof is not None and not verifies(pos, yes.proof):
                    raise ValueError(f"invalid certificate: {family} {seed} {policy}")
                cost = None if yes.proof is None else yes.opened
                row = (cost, yes.prepass, no.proof is not None)
                stats[family, policy].append(row)
                if len(families) > 1:
                    stats["total", policy].append(row)
                if trace:
                    length = len(yes.proof) if yes.proof is not None else ""
                    trace.writerow([family, seed, policy, yes.opened, length, no.opened,
                                    yes.prepass, no.prepass])
    if any(fp for rows in stats.values() for _, _, fp in rows):
        raise ValueError("a solver returned a proof for a non-derivable atom")
    return stats


def summary(stats, out):
    out.writerow(["family", "policy", "pairs", *(f"solved_{b}" for b in BUDGETS),
                  "solved_64_incl_prepass", "median_prepass",
                  "median_capped_256", "false_positives_256"])
    families = sorted({f for f, _ in stats}, key=lambda f: (f == "total", f))
    for family in families:
        for policy in POLICIES:
            costs, overheads, errors = zip(*stats[family, policy])
            charged = sum(c is not None and c + t <= 64 for c, t in zip(costs, overheads))
            wins = [sum(c is not None and c <= b for c in costs) for b in BUDGETS]
            cap = median(max(BUDGETS) if c is None else c for c in costs)
            out.writerow([family, policy, len(costs), *wins, charged,
                          median(overheads), cap, sum(errors)])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--count", type=int, default=100, help="pairs per family")
    ap.add_argument("--start", type=int, default=0, help="first seed")
    ap.add_argument("--suite", choices=("planted", "random"), default="planted")
    ap.add_argument("--trace", help="optional per-pair CSV path")
    args = ap.parse_args()
    if args.count < 1:
        ap.error("--count must be positive")
    if args.trace:
        with open(args.trace, "w", encoding="utf-8", newline="") as f:
            stats = run(args.count, args.start, args.suite, csv.writer(f, lineterminator="\n"))
    else:
        stats = run(args.count, args.start, args.suite)
    summary(stats, csv.writer(sys.stdout, lineterminator="\n"))


if __name__ == "__main__":
    main()
