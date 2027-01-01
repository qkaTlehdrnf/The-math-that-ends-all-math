"""Experiment 2: real axioms with variables and substitution.

python3 run.py

Part A: each goal from the axioms alone, one-way vs two-way search.
Part B: goals in textbook order; every proved goal is added as a new
        axiom (a lemma) for the goals after it. Two-way search.
"""
import sys
import time

from terms import check_proof, size, show
from search import one_way, two_way
from theories import GROUP, PEANO, GROUP_GOALS, PEANO_GOALS

BUDGET = 300_000
SLACK = 10
SYSTEMS = [("group theory", GROUP, GROUP_GOALS, ["e"]),
           ("Peano arithmetic", PEANO, PEANO_GOALS, ["0"])]


def limit(s, t):
    return max(size(s), size(t)) + SLACK


def cell(proof, cost):
    return f"{len(proof)} steps / {cost}" if proof is not None else f"not found / {cost}+"


def part_a():
    print("## A. Axioms only: proof length / terms generated\n")
    print("| system | goal | one-way | two-way |")
    print("| --- | --- | --- | --- |")
    for sysname, rules, goals, consts in SYSTEMS:
        for name, s, t in goals:
            row = []
            for fn in (one_way, two_way):
                proof, cost = fn(s, t, rules, consts, limit(s, t), BUDGET)
                if proof is not None:
                    assert check_proof(s, t, proof, rules), (sysname, name, fn.__name__)
                row.append(cell(proof, cost))
            print(f"| {sysname} | {name}: {show(s)} = {show(t)} | {row[0]} | {row[1]} |")
            sys.stdout.flush()


def part_b():
    print("\n## B. Proved goals become new axioms (two-way search)\n")
    print("| system | goal | axioms only | with earlier lemmas | lemmas available |")
    print("| --- | --- | --- | --- | --- |")
    for sysname, rules, goals, consts in SYSTEMS:
        lemmas = []
        for name, s, t in goals:
            base = two_way(s, t, rules, consts, limit(s, t), BUDGET)
            rich = rules + lemmas
            proof, cost = two_way(s, t, rich, consts, limit(s, t), BUDGET)
            if proof is not None:
                assert check_proof(s, t, proof, rich)
                lemmas.append((f"L:{name}", s, t))
            print(f"| {sysname} | {name} | {cell(*base)} | {cell(proof, cost)} | {len(rich) - len(rules)} |")
            sys.stdout.flush()


if __name__ == "__main__":
    t0 = time.time()
    part_a()
    part_b()
    print(f"\n(budget {BUDGET} terms per search, term size limit = larger side + {SLACK}, {time.time() - t0:.0f}s)")
