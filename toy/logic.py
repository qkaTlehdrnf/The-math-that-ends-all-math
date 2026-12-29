"""Ground definite Horn rules, their least model and proof replay."""
from dataclasses import dataclass

Atom = int


@dataclass(frozen=True)
class Rule:
    body: tuple[Atom, ...]
    head: Atom


@dataclass(frozen=True)
class Problem:
    facts: frozenset[Atom]
    rules: tuple[Rule, ...]
    goal: Atom


@dataclass(frozen=True)
class Result:
    opened: int
    # Rule indices in topological order. None means no proof was returned.
    proof: tuple[int, ...] | None
    # Extra rule visits during the optional goal-relevance traversal.
    prepass: int = 0


def closure(p: Problem) -> set[Atom]:
    """Reference semantics, independent of the search policies."""
    known = set(p.facts)
    while True:
        before = len(known)
        for r in p.rules:
            if known.issuperset(r.body):
                known.add(r.head)
        if len(known) == before:
            return known


def verifies(p: Problem, proof: tuple[int, ...] | None) -> bool:
    """Replay only the supplied steps against the original problem."""
    if proof is None:
        return False
    known = set(p.facts)
    for index in proof:
        if type(index) is not int or not 0 <= index < len(p.rules):
            return False
        r = p.rules[index]
        if not known.issuperset(r.body):
            return False
        known.add(r.head)
    return p.goal in known
