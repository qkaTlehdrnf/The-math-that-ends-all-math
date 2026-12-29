"""End-to-end solver costs for methods that open each rule at most once."""
import gc
import random
from statistics import median
from time import perf_counter

from .benchmark import FAMILIES, instances, random_instances
from .logic import verifies
from .search import solve

METHODS = ("memo", "forward", "alternate", "small", "cone_forward", "cone_small")


def measure(problems, repeats=5):
    """Time indexing through proof replay, without a rule cutoff on these DAGs."""
    timings = {name: [] for name in METHODS}
    rng = random.Random(42)
    for _ in range(repeats):
        for name in rng.sample(METHODS, len(METHODS)):
            gc.collect()
            start = perf_counter()
            for problem in problems:
                out = solve(problem, name, len(problem.rules))
                if not verifies(problem, out.proof):
                    raise ValueError(f"{name}: missing or invalid proof")
            timings[name].append(perf_counter() - start)
    for name in METHODS:
        print(f"{name:15} {median(timings[name]) * 1000:8.2f} ms")


if __name__ == "__main__":
    print("Planted, 500 reachable goals, median of 5 passes")
    measure([instances(f, seed)[0] for f in FAMILIES for seed in range(100)])
    print("Random, 500 reachable goals, median of 5 passes")
    measure([random_instances(seed)[0] for seed in range(1000, 1500)])
