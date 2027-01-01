"""Plain two-way search (experiment 2) vs docking-guided two-way search.

python3 run_guided.py
Prices: contact 0 costs 3, contact 1 costs 2, contact 2 or more costs 1.
"""
import sys

from analyze import SYSTEMS, SLACK, size, two_way
from guided import guided_two_way
from terms import check_proof

BUDGET = 300_000
PRICES = {0: 3, 1: 2, "default": 1}


def cell(p, c):
    return f"{len(p)} steps / {c}" if p is not None else f"not found / {c}+"


def main():
    print("| system | goal | pieces | plain two-way | docking-guided |")
    print("| --- | --- | --- | --- | --- |")
    for sysname, rules, goals, consts in SYSTEMS:
        lemmas = []
        for name, s, t in goals:
            ms = max(size(s), size(t)) + SLACK
            for label, rs in (("axioms", rules), ("axioms + lemmas", rules + lemmas)):
                a = two_way(s, t, rs, consts, ms, BUDGET)
                b = guided_two_way(s, t, rs, consts, ms, BUDGET, PRICES)
                for p, _ in (a, b):
                    if p is not None:
                        assert check_proof(s, t, p, rs)
                print(f"| {sysname} | {name} | {label} | {cell(*a)} | {cell(*b)} |")
                sys.stdout.flush()
            if a[0] is not None:
                lemmas.append((f"L:{name}", s, t))


if __name__ == "__main__":
    main()
