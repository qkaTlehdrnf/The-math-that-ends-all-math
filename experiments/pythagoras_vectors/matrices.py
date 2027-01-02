"""Exact matrices for proof steps.

A formula (or any term) is a 0/1 vector x. Each axis asks one yes/no
question: "is symbol f at place p?". Nothing is rounded or learned, and
the formula can be read back from the vector (`unvec`).

Using "left = right" at a place is one matrix M on (x, 1):
    x' = M x
M copies the filled-in parts from where the left side holds them to where
the right side puts them, writes the fixed symbols of the right side (this
is what the extra 1 is for), and leaves everything outside untouched.
"""
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "equational"))
sys.path.insert(0, str(HERE.parent / "vector_docking"))
from terms import is_var, positions  # noqa: E402
from vecshape import Piece, vec  # noqa: E402

ONE = ("one",)                                  # the extra axis, always 1


class Space:
    """The finite list of axes needed for the given terms."""
    def __init__(self, terms):
        self.axes = [ONE] + sorted({k for t in terms for k in vec(t)}, key=lambda k: (len(k[0]), k))
        self.index = {k: i for i, k in enumerate(self.axes)}
        self.symbols = sorted({k[1] for k in self.axes[1:]})
        self.paths = sorted({k[0] for k in self.axes[1:]}, key=lambda p: (len(p), p))

    def vector(self, t):
        x = np.zeros(len(self.axes), np.int64)
        x[0] = 1
        for k in vec(t):
            x[self.index[k]] = 1
        return x

    def socket(self, side, at):
        """Row vector of the fixed symbols of one side placed at `at`."""
        s = np.zeros(len(self.axes), np.int64)
        for p, u in positions(side):
            if not is_var(u):
                s[self.index[at + p, u[0]]] = 1
        return s

    def step(self, left, right, at, filled):
        """Matrix of replacing `left` by `right` at place `at`. `filled`
        gives the terms of variables that occur only in `right`."""
        pc, n = Piece("", left, right), len(self.axes)
        M = np.zeros((n, n), np.int64)
        M[0, 0] = 1
        for (p, f), i in list(self.index.items())[1:]:
            if p[:len(at)] != at:
                M[i, i] = 1                     # outside the place: unchanged
        for (p, f) in pc.R:
            M[self.index[at + p, f], 0] = 1     # fixed symbols of the right side
        for var, outs in pc.b.items():
            for b in outs:
                if var in pc.a:
                    a = at + pc.a[var][0]
                    for (p, f), j in list(self.index.items())[1:]:
                        if p[:len(a)] == a:
                            k = (at + b + p[len(a):], f)
                            if k in self.index:
                                M[self.index[k], j] = 1
                else:
                    for (p, f) in vec(filled[var]):
                        M[self.index[at + b + p, f], 0] = 1
        return M


def unvec(keys):
    """Read the term back from its set of (place, symbol) pairs."""
    table = {}
    for p, f in keys:
        if p in table:
            raise ValueError("two symbols at one place")
        table[p] = f

    def build(p):
        kids = []
        while p + (len(kids) + 1,) in table:
            kids.append(build(p + (len(kids) + 1,)))
        return (table[p], *kids)
    return build(())
