"""Two checks that the method does not "prove" too much:
  * spoil every 4th theorem (add 1 to the right side): none of them may be accepted;
  * leave out one condition at a time: which conditions were really needed?"""
import json, multiprocessing as mp, signal

from engine import Fail
from load import load, prover
from poly import ONE

T = load()


def solve(t, drop):
    for _, l, r, h, w in t.goals:
        keep = lambda xs: [x for x in xs if x[0].split("_")[0] != drop]
        try: prover(t, keep(h), keep(w)).prove(l, r + ONE if drop == "spoil" else r)
        except Fail: return False
    return True


def work(a):
    signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError()))
    signal.alarm(4)
    try: return *a, solve(T[a[0]], a[1])
    except TimeoutError: return *a, False
    finally: signal.alarm(0)


if __name__ == "__main__":
    spoil = [(i, "spoil") for i in range(0, len(T), 4)]
    conds = [(i, f"h{k}") for i, t in enumerate(T) if not t.states for k, c in enumerate(t.conds) if "!=" not in c]
    with mp.Pool() as pool:
        bad = [T[i].name for i, _, ok in pool.map(work, spoil, 5) if ok]
        free = [(T[i].name, T[i].conds[int(d[1:])]) for i, d, ok in pool.map(work, conds, 5) if ok]
    print(f"spoiled theorems accepted: {len(bad)}/{len(spoil)} {bad}")
    print(f"conditions that were not needed: {len(free)}/{len(conds)}")
    json.dump(dict(spoiled=len(spoil), accepted=bad, conditions=len(conds), unneeded=free), open("robust.json", "w"), ensure_ascii=False, indent=1)
