"""Two-way docking search that also looks at a sketch of the proof.

Every new term is scored by how near it lies to some waypoint and how far
along that waypoint is. The sketch only orders the queue: a wrong sketch
costs time but cannot make a wrong proof. All variants share this code:
  docking   no sketch                     goal      sketch = the goal alone
  line      straight line start -> goal   diffusion denoised waypoints
  regression  one-shot predicted waypoints
"""
import heapq

import numpy as np

from problems import AXIOMS, CONSTS, POOL, PRICES, SLACK, size, steps
from guided import _join, price_table


def search(s, t, hyps, budget, latent=None, sketches=None, weight=0.0, near=1.0, prices=PRICES):
    """sketches: array (n, K, DIM) of waypoints, or (1, 0, DIM) for goal only."""
    rules, limit = AXIOMS + hyps, max(size(s), size(t)) + SLACK
    price = price_table(rules, prices)
    guides = None
    if sketches is not None:
        zs, zt = latent(s), latent(t)
        n, k = sketches.shape[:2]
        pts = [np.concatenate([sketches.reshape(-1, sketches.shape[-1]), end[None]])
               for end in (zt, zs)]
        left = np.tile(1 - np.arange(1, k + 1) / (k + 1), n)
        guides = [(pts[0], np.append(left, 0.0)), (pts[1], np.append(1 - left, 0.0))]

    def remaining(v, side):
        if guides is None:
            return 0.0
        P, left = guides[side]
        d = np.sqrt(((P - latent(v)) ** 2).sum(1)) / latent.hop
        return weight * float((near * d + left).min())

    tab, dist = ({s: None}, {t: None}), ({s: 0.0}, {t: 0.0})
    heap, done, h = ([(0.0, 0, s)], [(0.0, 0, t)]), (set(), set()), ({}, {})
    made, tick = 0, 0
    while (heap[0] or heap[1]) and made < budget:
        k = 1 if not heap[0] else 0 if not heap[1] else int(len(heap[1]) < len(heap[0]))
        _, _, u = heapq.heappop(heap[k])
        if u in done[k]:
            continue
        done[k].add(u)
        g = dist[k][u]
        for v, st in steps(u, rules, POOL):
            if size(v) > limit:
                continue
            nd = g + price[(st[0], st[1])]
            if v not in tab[k]:
                made += 1
                h[k][v] = remaining(v, k)
            if nd < dist[k].get(v, 1e9) and v not in done[k]:
                dist[k][v], tab[k][v], tick = nd, (u, st), tick + 1
                heapq.heappush(heap[k], (nd + h[k].get(v, 0.0), tick, v))
            if v in tab[1 - k]:
                return _join(tab, v, k), made
    return None, made
