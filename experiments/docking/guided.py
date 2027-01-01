"""Docking-guided two-way search.

Same moves as experiment 2, but each attachment has a price that depends
on its contact size: floppy attachments (little rigid surface) cost more,
tight ones cost less. Both ends grow by cheapest total price first
(uniform-cost search), and stop when they meet.
"""
import heapq
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "equational"))
from terms import steps, size, variables  # noqa: E402
from docking import skeleton  # noqa: E402


def price_table(rules, prices):
    table = {}
    for name, l, r in rules:
        for d, sock in (("->", l), ("<-", r)):
            k = skeleton(sock)
            table[(name, d)] = prices.get(k, prices["default"])
    return table


def guided_two_way(s, t, rules, consts, max_size, budget, prices):
    pt = price_table(rules, prices)
    vs = sorted(variables(s) | variables(t)) or ["x"]
    pool = vs + [(c,) for c in consts]
    side = {0: {s: None}, 1: {t: None}}
    dist = {0: {s: 0.0}, 1: {t: 0.0}}
    heap = {0: [(0.0, 0, s)], 1: [(0.0, 0, t)]}
    done = {0: set(), 1: set()}
    cost, tick = 0, 0
    if s == t:
        return [], 0
    while (heap[0] or heap[1]) and cost < budget:
        k = 0 if heap[0] and (not heap[1] or heap[0][0][0] <= heap[1][0][0]) else 1
        g, _, u = heapq.heappop(heap[k])
        if u in done[k]:
            continue
        done[k].add(u)
        for v, step in steps(u, rules, pool):
            if size(v) > max_size:
                continue
            nd = g + pt[(step[0], step[1])]
            if v not in side[k]:
                cost += 1
            if v not in dist[k] or nd < dist[k][v]:
                dist[k][v] = nd
                side[k][v] = (u, step)
                tick += 1
                heapq.heappush(heap[k], (nd, tick, v))
            if v in side[1 - k]:
                return _join(side, v, k), cost
    return None, cost


def _inv(step):
    n, d, p, s = step
    return (n, "<-" if d == "->" else "->", p, s)


def _join(side, meet, k):
    def walk(tab, e):
        out = []
        while tab[e] is not None:
            prev, st = tab[e]
            out.append(st)
            e = prev
        return out[::-1]
    head = walk(side[0], meet)
    tail = [_inv(st) for st in walk(side[1], meet)[::-1]]
    return head + tail
