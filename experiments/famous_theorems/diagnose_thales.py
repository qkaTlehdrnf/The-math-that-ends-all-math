"""Why was docking-guided search slow on Thales?

python3 diagnose_thales.py     # runs the settings in parallel, about 1-2 min

Separates two design choices of the guided search: the price of a piece
(by contact size, or 1 for all) and which end grows next (the end whose
next term is cheapest, the end with fewer waiting terms, or only the start).
"""
import heapq
import sys
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
for d in ("equational", "docking"):
    sys.path.insert(0, str(HERE.parent / d))
sys.path.insert(0, str(HERE))
from terms import size, steps  # noqa: E402
from guided import price_table  # noqa: E402
from inner import AXIOMS, PROBLEMS, CONSTS  # noqa: E402

CONTACT, FLAT = {0: 3, 1: 2, "default": 1}, {"default": 1}
SETTINGS = [(i, pl, rule) for i in range(3) for pl in ("contact", "flat")
            for rule in ("cheapest", "smaller", "start only")]


def search(job, budget=400_000):
    i, price_label, rule = job
    _, hyps, s, t = PROBLEMS[i]
    rules = AXIOMS + hyps
    limit = max(size(s), size(t)) + 6
    price = price_table(rules, CONTACT if price_label == "contact" else FLAT)
    # These problems have no variables; "x" matches the pool of guided.py.
    pool = ["x"] + [(c,) for c in CONSTS]
    dist = [{s: 0}, {t: 0}]
    heap = [[(0, 0, s)], [(0, 0, t)]]
    done = [set(), set()]
    made, by_piece, tick = [0, 0], [Counter(), Counter()], 0
    while (heap[0] or heap[1]) and sum(made) < budget:
        if rule == "start only" or not heap[1]:
            k = 0
        elif not heap[0]:
            k = 1
        elif rule == "cheapest":
            k = 0 if heap[0][0][0] <= heap[1][0][0] else 1
        else:
            k = 0 if len(heap[0]) <= len(heap[1]) else 1
        if not heap[k]:
            break
        g, _, u = heapq.heappop(heap[k])
        if u in done[k]:
            continue
        done[k].add(u)
        for v, st in steps(u, rules, pool):
            if size(v) > limit:
                continue
            nd = g + price[(st[0], st[1])]
            if v not in dist[k]:
                made[k] += 1
                by_piece[k][st[0] + st[1]] += 1
            if v not in dist[k] or nd < dist[k][v]:
                dist[k][v] = nd
                tick += 1
                heapq.heappush(heap[k], (nd, tick, v))
            if v in dist[1 - k]:
                return job, True, made, by_piece[1].most_common(4)
    return job, False, made, by_piece[1].most_common(4)


def main():
    with Pool(3) as workers:
        results = workers.map(search, SETTINGS, chunksize=1)
    print("| theorem | prices | which end grows | found | made from start | made from goal | total | top pieces on goal end |")
    print("| --- | --- | --- | --- | --- | --- | --- | --- |")
    for (i, p, rule), ok, made, top in results:
        name = PROBLEMS[i][0].split(":")[0]
        pieces = ", ".join(f"{n} {c}" for n, c in top)
        print(f"| {name} | {p} | {rule} | {'yes' if ok else 'no'} | {made[0]} | {made[1]} | {sum(made)} | {pieces} |")


if __name__ == "__main__":
    main()
