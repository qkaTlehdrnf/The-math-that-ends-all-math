"""Two-way search of experiment 5 for the two formulas."""
import guided
import search  # noqa: F401
from inner import use_types
from terms import check_proof, positions, size


def prove(s, t, rules, budget=200000):
    use_types()
    consts = sorted({u[0] for e in (s, t) for _, u in positions(e) if len(u) == 1} | {"0"})
    p, made = guided.guided_two_way(s, t, rules, consts, max(size(s), size(t)) + 6, budget, {0: 3, 1: 2, "default": 1})
    assert p is not None and check_proof(s, t, p, rules)
    return p, made
