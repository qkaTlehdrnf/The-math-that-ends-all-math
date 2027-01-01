"""Experiment 3: docking analysis of the axiom systems of experiment 2.

python3 analyze.py
"""
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "equational"))
from terms import size, show, steps, positions, is_var  # noqa: E402
from search import two_way  # noqa: E402
from theories import GROUP, PEANO, GROUP_GOALS, PEANO_GOALS  # noqa: E402
from docking import pieces, describe, fusions, skeleton  # noqa: E402

SLACK, BUDGET = 10, 300_000
SYSTEMS = [("group theory", GROUP, GROUP_GOALS, ["e"]),
           ("Peano arithmetic", PEANO, PEANO_GOALS, ["0"])]


def solve_all(rules, goals, consts):
    """Solve goals in order, adding each proof as a lemma (experiment 2, part B)."""
    lemmas, solved = [], []
    for name, s, t in goals:
        rich = rules + lemmas
        proof, cost = two_way(s, t, rich, consts, max(size(s), size(t)) + SLACK, BUDGET)
        if proof is not None:
            solved.append((name, s, t, proof, rich))
            lemmas.append((f"L:{name}", s, t))
    return lemmas, solved


def replay(s, proof, rules):
    from terms import subst, replace
    table = {n: (l, r) for n, l, r in rules}
    terms = [s]
    t = s
    for name, d, path, sub in proof:
        l, r = table[name]
        b = r if d == "->" else l
        t = replace(t, path, subst(b, sub))
        terms.append(t)
    return terms


def main():
    for sysname, rules, goals, consts in SYSTEMS:
        lemmas, solved = solve_all(rules, goals, consts)
        allr = rules + lemmas
        P = pieces(allr)
        print(f"\n## {sysname}\n")
        print("### Pieces\n")
        print("| piece | contact size | arms | tied arms | new arms on output |")
        print("| --- | --- | --- | --- | --- |")
        for p in P:
            d = describe(p)
            print(f"| {d['piece']} `{show(p[2])}` → `{show(p[3])}` | {d['contact']} | {d['arms']} | {d['tied']} | {d['fresh']} |")

        print("\n### Fusion map (rigid overlaps of column piece onto row piece's output)\n")
        ax = pieces(rules)
        names = [f"{n}{d}" for n, d, _, _ in ax]
        print("| after \\ then | " + " | ".join(names) + " |")
        print("| --- |" + " --- |" * len(names))
        for p in ax:
            print(f"| {p[0]}{p[1]} | " + " | ".join(str(fusions(p, q)) for q in ax) + " |")

        # Used vs available contact sizes along every found proof.
        used, avail = Counter(), Counter()
        for name, s, t, proof, rich in solved:
            table = {n: (l, r) for n, l, r in rich}
            terms = replay(s, proof, rich)
            pool = sorted({v for v in ("x", "y", "z")}) + [(c,) for c in consts]
            for cur, (rn, d, path, sub) in zip(terms, proof):
                l, r = table[rn]
                used[skeleton(l if d == "->" else r)] += 1
                for _, (rn2, d2, _, _) in steps(cur, rich, pool):
                    l2, r2 = table[rn2]
                    avail[skeleton(l2 if d2 == "->" else r2)] += 1
        print("\n### Contact size: steps used in proofs vs steps that were possible\n")
        print("| contact size | used in proofs | share used | possible at those points | share possible | enrichment |")
        print("| --- | --- | --- | --- | --- | --- |")
        U, A = sum(used.values()), sum(avail.values())
        for k in sorted(set(used) | set(avail)):
            su, sa = used[k] / U, avail[k] / A
            enr = f"{su / sa:.1f}x" if sa else "-"
            print(f"| {k} | {used[k]} | {su:.0%} | {avail[k]} | {sa:.0%} | {enr} |")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
