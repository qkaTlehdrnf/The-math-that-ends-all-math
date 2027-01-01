"""Three ways to search for a proof of `goal`.

Every searcher counts `cost` = number of times it looks at a rule.
That is the same unit for all three, so the numbers are comparable.

forward  : radial expansion from the axioms (AlphaGeometry style).
backward : goal-directed AND-OR tree search (like Lean tactics).
bidirect : first grow the goal's backward cone, then expand forward
           from the axioms only inside that cone. The two waves meet.
"""


def _forward(theory, goal, allowed=None, rounds=None):
    known = {a: None for a in theory.axioms}      # fact -> rule index that derived it
    missing = [len(set(r.premises)) for r in theory.rules]
    cost = 0
    queue = list(theory.axioms)
    if goal in known:
        return known, cost
    r = 0
    while queue and (rounds is None or r < rounds):
        r += 1
        nxt = []
        for f in queue:
            for ri in theory.by_premise.get(f, []):
                cost += 1
                missing[ri] -= 1
                if missing[ri] == 0:
                    c = theory.rules[ri].conclusion
                    if c in known or (allowed is not None and c not in allowed):
                        continue
                    known[c] = ri
                    if c == goal:
                        return known, cost
                    nxt.append(c)
        queue = nxt
    if rounds is not None:
        return known, cost
    return None, cost


def forward(theory, goal):
    known, cost = _forward(theory, goal)
    return (extract(theory, known, goal) if known else None), cost


def backward(theory, goal, start=None, cost0=0):
    """Depth-first AND-OR search with memo. Returns proof or None.
    `start` = facts already known (with the rule that derived each)."""
    proved = dict(start) if start else {a: None for a in theory.axioms}
    failed = set()
    cost = cost0

    def prove(f, stack):
        nonlocal cost
        if f in proved:
            return True
        if f in failed or f in stack:
            return False
        stack.add(f)
        for ri in theory.by_conclusion.get(f, []):
            cost += 1
            if all(prove(p, stack) for p in theory.rules[ri].premises):
                proved[f] = ri
                stack.discard(f)
                return True
        stack.discard(f)
        # A failure found while an ancestor was on the stack may be a cycle
        # artifact, so only cache failures at the top level.
        if not stack:
            failed.add(f)
        return False

    import sys
    sys.setrecursionlimit(100000)
    ok = prove(goal, set())
    return (extract(theory, proved, goal) if ok else None), cost


def bidirect(theory, goal):
    cone = {goal}
    frontier = [goal]
    cost = 0
    while frontier:
        nxt = []
        for f in frontier:
            for ri in theory.by_conclusion.get(f, []):
                cost += 1
                for p in theory.rules[ri].premises:
                    if p not in cone:
                        cone.add(p)
                        nxt.append(p)
        frontier = nxt
    known, c2 = _forward(theory, goal, allowed=cone)
    return (extract(theory, known, goal) if known else None), cost + c2


def extract(theory, derived_by, goal):
    """Proof DAG as {fact: rule index} restricted to what the goal needs."""
    proof, stack = {}, [goal]
    while stack:
        f = stack.pop()
        if f in proof or derived_by.get(f) is None:
            continue
        ri = derived_by[f]
        proof[f] = ri
        stack.extend(theory.rules[ri].premises)
    return proof


def shape(theory, proof, goal):
    """Linear length (steps when written line by line) and DAG depth
    (rounds when every independent step runs at the same time)."""
    memo = {}

    def depth(f):
        if f not in proof:
            return 0
        if f not in memo:
            memo[f] = 1 + max(depth(p) for p in theory.rules[proof[f]].premises)
        return memo[f]

    return len(proof), depth(goal)


def check(theory, proof, goal):
    """Verify a proof independently: every step's premises are axioms or
    earlier proved facts, and the goal is reached."""
    done = set(theory.axioms)
    pending = dict(proof)
    while pending:
        progress = [f for f, ri in pending.items()
                    if all(p in done for p in theory.rules[ri].premises)
                    and theory.rules[ri].conclusion == f]
        if not progress:
            return False
        for f in progress:
            done.add(f)
            del pending[f]
    return goal in done


def hybrid(theory, goal, rounds=2):
    """Radial wave from the axioms for a few rounds (a cheap lemma base),
    then goal-directed tree search that stops as soon as it touches the
    wave. The two directions meet in the middle."""
    known, cost = _forward(theory, goal, rounds=rounds)
    if goal in known:
        return extract(theory, known, goal), cost
    return backward(theory, goal, start=known, cost0=cost)
