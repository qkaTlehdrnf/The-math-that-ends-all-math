"""Print the Pythagoras proof line by line. python3 show_proof.py"""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
for d in ("equational", "docking"):
    sys.path.insert(0, str(HERE.parent / d))
sys.path.insert(0, str(HERE))
from terms import size, show  # noqa: E402
from guided import guided_two_way  # noqa: E402
from analyze import replay  # noqa: E402
from inner import AXIOMS, PROBLEMS, CONSTS, use_types  # noqa: E402

use_types()
PRICES, SLACK, BUDGET = {0: 3, 1: 2, "default": 1}, 6, 400_000

name, hyps, s, t = PROBLEMS[0]
rules = AXIOMS + hyps
p, _ = guided_two_way(s, t, rules, CONSTS, max(size(s), size(t)) + SLACK, BUDGET, PRICES)
seq = replay(s, p, rules)
print(f"| step | term | piece used |\n| --- | --- | --- |\n| 0 | `{show(seq[0])}` | |")
for i, (x, st) in enumerate(zip(seq[1:], p), 1):
    print(f"| {i} | `{show(x)}` | {st[0]} {'left to right' if st[1] == '->' else 'right to left'} |")
