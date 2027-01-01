"""Random toy theories made of Horn rules.

A theory has facts 0..n_facts-1. The first n_axioms facts are axioms.
Each rule says: if all premises hold, the conclusion holds.
This is the smallest setting where "combining axioms to reach a goal"
and "a proof is a DAG, not a line" can both be measured.
"""
import random
from dataclasses import dataclass, field


@dataclass
class Rule:
    premises: tuple
    conclusion: int


@dataclass
class Theory:
    n_facts: int
    axioms: frozenset
    rules: list
    by_premise: dict = field(default_factory=dict)
    by_conclusion: dict = field(default_factory=dict)

    def __post_init__(self):
        for i, r in enumerate(self.rules):
            for p in set(r.premises):
                self.by_premise.setdefault(p, []).append(i)
            self.by_conclusion.setdefault(r.conclusion, []).append(i)


def random_theory(n_facts=600, n_axioms=20, n_rules=1500, max_premises=3,
                  locality=60, seed=0):
    """Facts are ordered; a rule's premises come from facts shortly before
    its conclusion (within `locality`). That gives deep derivation chains,
    like a real theory where lemmas build on nearby lemmas. Rules are
    generated without checking derivability, so many are dead ends."""
    rng = random.Random(seed)
    rules = []
    for _ in range(n_rules):
        c = rng.randrange(n_axioms, n_facts)
        k = rng.randint(1, max_premises)
        lo = max(0, c - locality)
        prem = tuple(sorted(set(rng.randrange(lo, c) for _ in range(k))))
        rules.append(Rule(prem, c))
    return Theory(n_facts, frozenset(range(n_axioms)), rules)


def closure(theory):
    """All derivable facts with their derivation depth (number of rule layers)."""
    depth = {a: 0 for a in theory.axioms}
    missing = [len(set(r.premises)) for r in theory.rules]
    queue = list(theory.axioms)
    while queue:
        nxt = []
        for f in queue:
            for ri in theory.by_premise.get(f, []):
                missing[ri] -= 1
                if missing[ri] == 0:
                    r = theory.rules[ri]
                    if r.conclusion not in depth:
                        depth[r.conclusion] = 1 + max(depth[p] for p in r.premises)
                        nxt.append(r.conclusion)
        queue = nxt
    return depth
