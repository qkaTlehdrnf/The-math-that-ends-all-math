"""Check case truth with numbers (evidence, not proof).

    python3 cases/check_numeric.py [round1/practice.json ...]   # default: every case file

true  : holds for random vectors in 3, 4 and 5 dimensions that satisfy the
        conditions; and dropping any one condition makes it fail.
false : the recorded integer counterexample satisfies the conditions exactly
        and breaks the conclusion.
past_failure cases are statements believed true, and are checked as true.
Made by the Claude agent of the cases department (사례부).
"""
import sys

import numpy as np

from load import files, problem, read

TRIALS, TOL = 100, 1e-8


def value(t, env):
    h, *xs = t
    if h in env:
        return env[h]
    if h == "0":
        return 0
    xs = [value(x, env) for x in xs]
    if h == "dot":
        return xs[0] @ xs[1]
    return -xs[0] if h in ("neg", "vneg") else xs[0] + xs[1]


def gaps(eqs, env):
    """left - right of every equation, as one flat array."""
    return np.array([x for l, r in eqs
                     for x in np.ravel(value(l, env) - value(r, env))], float)


def sample(eqs, dim, rng):
    """Random a, b, p moved onto the conditions by Gauss-Newton."""
    def env(x):
        return dict(zip("abp", x.reshape(3, dim)))
    for _ in range(50):
        x = rng.normal(size=3 * dim)
        for _ in range(40 if eqs else 0):
            g = gaps(eqs, env(x))
            if abs(g).max() < 1e-12:
                break
            # equations are quadratic, so central differences are exact
            jac = np.stack([(gaps(eqs, env(x + e)) - gaps(eqs, env(x - e))) / 2
                            for e in np.eye(len(x))], 1)
            x = x - np.linalg.lstsq(jac, g, rcond=None)[0]
        v = env(x)
        ok = not eqs or abs(gaps(eqs, v)).max() < 1e-10
        if ok and all(.1 < np.linalg.norm(u) < 10 for u in v.values()):
            return v
    raise RuntimeError("no random vectors satisfy the conditions")


def worst(eqs, goal, rng, trials):
    return max(abs(gaps([goal], sample(eqs, dim, rng))).max()
               for dim in (3, 4, 5) for _ in range(trials))


def check(case, rng):
    _, hyps, lhs, rhs = problem(case)
    eqs, goal = [(l, r) for _, l, r in hyps], (lhs, rhs)
    if case["kind"] == "false":
        v = {k: np.array(x, dtype=int) for k, x in case["counterexample"].items()}
        ok = not gaps(eqs, v).any() and gaps([goal], v).any()
        return ok, f"counterexample: left {value(lhs, v)}, right {value(rhs, v)}"
    err = worst(eqs, goal, rng, TRIALS)
    idle = [n for i, (n, _, _) in enumerate(hyps)
            if worst(eqs[:i] + eqs[i + 1:], goal, rng, 5) < 1e-3]
    note = f"{3 * TRIALS} samples, largest error {err:.1e}"
    if hyps:
        note += f", unneeded conditions: {', '.join(idle) or 'none'}"
    return err < TOL and not idle, note


if __name__ == "__main__":
    rng, bad = np.random.default_rng(0), 0
    for case in (c for f in sys.argv[1:] or files() for c in read(f)):
        ok, note = check(case, rng)
        bad += not ok
        print("ok  " if ok else "FAIL", case["id"], case["kind"], "|", note)
    sys.exit(bool(bad))
