"""Compare direction, result sharing and immediate joins on the same rules."""
from collections import defaultdict, deque

from .logic import Atom, Problem, Result

POLICIES = (
    "tree", "memo", "forward", "backward", "backward_meet",
    "alternate", "meet", "small_only", "small", "cone_forward", "cone_small",
)


def _extract(p: Problem, via: dict[Atom, int]) -> tuple[int, ...] | None:
    """Keep one derivation per atom, omit irrelevant work and shared duplicates."""
    if p.goal not in p.facts and p.goal not in via:
        return None
    emitted = set(p.facts)
    order = []

    def visit(a):
        if a not in emitted:
            for b in p.rules[via[a]].body:
                visit(b)
            order.append(via[a])
            emitted.add(a)

    visit(p.goal)
    return tuple(order)


def _dfs(p, heads, limit, memo):
    """Backward depth-first baselines. Only used on the acyclic instances."""
    opened = 0
    via, dead, active = {}, set(), set()

    def prove(a):
        nonlocal opened
        if a in p.facts or (memo and a in via):
            return True
        if memo and a in dead:
            return False
        if a in active:
            raise ValueError("tree/memo require acyclic inputs")
        active.add(a)
        for i in heads.get(a, ()):
            if opened == limit:
                break
            opened += 1
            if all(prove(b) for b in p.rules[i].body):
                active.remove(a)
                via[a] = i
                return True
        active.remove(a)
        dead.add(a)
        return False

    ok = prove(p.goal)
    return Result(opened, _extract(p, via) if ok else None)


def solve(p: Problem, policy: str, limit: int) -> Result:
    """One unit buys opening a rule. Indexing and propagation are not priced."""
    if policy not in POLICIES or limit < 0:
        raise ValueError("unknown policy or negative limit")
    heads = defaultdict(list)
    for i, r in enumerate(p.rules):
        heads[r.head].append(i)
    if policy in ("tree", "memo"):
        return _dfs(p, heads, limit, memo=policy == "memo")

    # Optimistic controls: give a full backward relevance pass away for free.
    prepass = 0
    relevant = None
    if policy.startswith("cone_"):
        policy = policy.removeprefix("cone_")
        relevant = set()
        stack = [p.goal]
        while stack:
            a = stack.pop()
            if a not in relevant and a not in p.facts:
                relevant.add(a)
                for i in heads.get(a, ()):
                    prepass += 1
                    stack.extend(p.rules[i].body)

    # Dicts are ordered FIFO sets. A rule can be ready, demanded, or both.
    ready, needed, join = {}, {}, {}
    known, demanded, opened = set(p.facts), set(), set()
    via = {}
    users = defaultdict(list)
    missing = [0] * len(p.rules)
    for i, r in enumerate(p.rules):
        if relevant is not None and r.head not in relevant:
            continue
        unknown = set(r.body) - known
        missing[i] = len(unknown)
        for a in unknown:
            users[a].append(i)
        if not unknown and r.head not in known:
            ready[i] = None

    def demand(a):
        if a in known or a in demanded:
            return
        demanded.add(a)
        for i in heads.get(a, ()):
            if i not in opened:
                needed[i] = None
                if i in ready:
                    join[i] = None

    def discard(i):
        for queue in (ready, needed, join):
            queue.pop(i, None)

    def fire(index):
        # An already opened AND-rule closes when its last premise is proved.
        pending = deque([index])
        while pending:
            i = pending.popleft()
            a = p.rules[i].head
            if a in known:
                continue
            known.add(a)
            via[a] = i
            for j in heads[a]:
                discard(j)
            for j in users[a]:
                if p.rules[j].head in known:
                    continue
                missing[j] -= 1
                if missing[j] == 0:
                    if j in opened:
                        pending.append(j)
                    else:
                        ready[j] = None
                        if j in needed:
                            join[j] = None

    def choose():
        if policy == "forward":
            return ready
        if policy == "backward":
            return needed
        if policy in ("backward_meet", "meet", "small") and join:
            return join
        if policy == "backward_meet":
            return needed
        if not ready or not needed:
            return ready or needed
        if policy in ("small_only", "small") and len(ready) != len(needed):
            return ready if len(ready) < len(needed) else needed
        return needed if len(opened) % 2 == 0 else ready

    if policy != "forward":
        demand(p.goal)
    while p.goal not in known and len(opened) < limit:
        candidates = choose()
        if not candidates:
            break
        i = next(iter(candidates))
        discard(i)
        opened.add(i)
        if missing[i] == 0:
            fire(i)
        else:
            for a in p.rules[i].body:
                demand(a)
    return Result(len(opened), _extract(p, via), prepass)
