"""Load a case file as (name, hyps, lhs, rhs) problems, as in inner.PROBLEMS.

    from load import load
    problems = load("round1/practice.json")

Made by the Claude agent of the cases department (사례부).
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "experiments" / "famous_theorems"))
from inner import is_vector  # noqa: E402

# head -> is each argument a vector?
ARGS = {"0": (), "a": (), "b": (), "p": (), "vadd": (True, True), "vneg": (True,),
        "dot": (True, True), "+": (False, False), "neg": (False,)}
KINDS = {"true", "false", "past_failure"}


def term(x):
    """JSON lists -> nested tuples, refusing unknown symbols and mixed types."""
    if not isinstance(x, list) or not x or x[0] not in ARGS:
        raise ValueError(f"not a closed term: {x!r}")
    t = (x[0],) + tuple(term(y) for y in x[1:])
    if tuple(is_vector(y) for y in t[1:]) != ARGS[t[0]]:
        raise ValueError(f"wrong number or type of arguments: {t!r}")
    return t


def equation(l, r):
    l, r = term(l), term(r)
    if is_vector(l) != is_vector(r):
        raise ValueError(f"vector = number: {l!r}, {r!r}")
    return l, r


def problem(case):
    if case["kind"] not in KINDS:
        raise ValueError(f"unknown kind: {case['kind']}")
    hyps = [(n, *equation(l, r)) for n, l, r in case["hyps"]]
    return (f"{case['id']} {case['name_ko']}", hyps, *equation(case["lhs"], case["rhs"]))


def read(path):
    """The raw case records. A relative path starts at cases/."""
    cases = json.loads((HERE / path).read_text(encoding="utf-8"))
    if len({c["id"] for c in cases}) != len(cases):
        raise ValueError("repeated id")
    return cases


def files():
    """Every case file, practice and test."""
    return sorted(str(p.relative_to(HERE)) for p in HERE.glob("round*/*.json"))


def load(path="round1/practice.json"):
    return [problem(c) for c in read(path)]


if __name__ == "__main__":
    sys.path.insert(0, str(HERE.parent / "experiments" / "equational"))
    from terms import show
    for name, hyps, lhs, rhs in (p for f in sys.argv[1:] or files() for p in load(f)):
        print(name)
        for n, l, r in hyps:
            print(f"    {n}: {show(l)} = {show(r)}")
        print(f"    => {show(lhs)} = {show(rhs)}")
