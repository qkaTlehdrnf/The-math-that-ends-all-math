"""Put a proved theorem into another proof, as vectors.

If P proves A and Q proves B using A, every vector p of Q that ends at "A is false here"
is replaced by p times all vectors of P. Since P's vectors add up to 1, p * (their sum) = p:
the total does not change, and A is no longer needed.
"""


def combine(q, name, p):
    """Q with the axiom called name replaced by its proof P."""
    lines, t = q
    inner, s = p
    at = [i for i, l in enumerate(lines) if l[0] == "axiom" and l[1] == name]
    keep = [l for i, l in enumerate(lines) if i not in at] + [l for l in inner if l[0] != "goal"]
    where = {("q", i): keep.index(l) for i, l in enumerate(lines) if i not in at}
    where.update({("p", i): keep.index(l) for i, l in enumerate(inner) if l[0] != "goal"})

    def go(t, known, side):
        if t[0] == "end":
            if side == "q" and t[1] in at: return go(s, known, "p")
            return ("end", where[side, t[1]])       # P's goal line (A is false) cannot be false here: A is false here
        if t[1] in known: return go(t[2] if known[t[1]] else t[3], known, side)
        return ("ask", t[1], go(t[2], {**known, t[1]: True}, side), go(t[3], {**known, t[1]: False}, side))
    return keep, go(t, {}, "q")
