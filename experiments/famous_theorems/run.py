"""Experiment 5: famous small theorems in an inner-product space.

python3 run.py
Compares one-way, two-way and docking-guided two-way search (experiments
2 and 3), checks every proof, and writes InnerProduct.lean for Lean.
"""
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
for d in ("equational", "docking"):
    sys.path.insert(0, str(HERE.parent / d))
sys.path.insert(0, str(HERE))
from terms import size, check_proof, show  # noqa: E402
from search import one_way, two_way  # noqa: E402
from guided import guided_two_way  # noqa: E402
from inner import AXIOMS, PROBLEMS, CONSTS, use_types  # noqa: E402

use_types()

BUDGET, SLACK = 400_000, 6
PRICES = {0: 3, 1: 2, "default": 1}


def cell(p, c, secs):
    return (f"{len(p)} steps / {c} ({secs:.0f}s)" if p is not None
            else f"not found / {c}+ ({secs:.0f}s)")


def main():
    print("| theorem | one-way | two-way | docking-guided |")
    print("| --- | --- | --- | --- |")
    found = []
    for name, hyps, s, t in PROBLEMS:
        rules = AXIOMS + hyps
        ms = max(size(s), size(t)) + SLACK
        row, best = [], None
        for label, fn in (("one", lambda: one_way(s, t, rules, CONSTS, ms, BUDGET)),
                          ("two", lambda: two_way(s, t, rules, CONSTS, ms, BUDGET)),
                          ("dock", lambda: guided_two_way(s, t, rules, CONSTS, ms, BUDGET, PRICES))):
            t0 = time.time()
            p, c = fn()
            if p is not None:
                assert check_proof(s, t, p, rules), (name, label)
                if best is None or len(p) < len(best):
                    best = p
            row.append(cell(p, c, time.time() - t0))
        print(f"| {name} | " + " | ".join(row) + " |")
        sys.stdout.flush()
        found.append((name, hyps, s, t, best))
    import lean_export
    lean_export.write(found, HERE / "InnerProduct.lean")


if __name__ == "__main__":
    main()
