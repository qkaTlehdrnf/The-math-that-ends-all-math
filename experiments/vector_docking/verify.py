"""Check the vector picture against symbolic rewriting, then compress it.

python3 verify.py

1. Exact: for every (piece, site) pair met along the search, `fits` must
   agree with symbolic matching, and for every step of every found proof,
   `join` must produce exactly vec(next term).
2. Compressed: project the vectors to D random dimensions
   (Johnson-Lindenstrauss) and see how often the inner-product fit test
   still gives the right answer.
"""
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "equational"))
sys.path.insert(0, str(HERE.parent / "docking"))
from terms import match, positions, size, steps, subst, variables  # noqa: E402
from analyze import SYSTEMS, solve_all, replay  # noqa: E402
from vecshape import Piece, vec, dot, shift  # noqa: E402


def pieces_of(rules):
    out = []
    for n, l, r in rules:
        out.append(Piece(n + "->", l, r))
        out.append(Piece(n + "<-", r, l))
    return out


def sample_terms(goals, rules, consts, per_goal=150):
    seen = []
    for _, s, t in goals:
        for start in (s, t):
            frontier, local = [start], {start}
            pool = sorted(variables(s) | variables(t)) or ["x"]
            pool = pool + [(c,) for c in consts]
            while frontier and len(local) < per_goal:
                nxt = []
                for u in frontier:
                    for v, _ in steps(u, rules, pool):
                        if v not in local and size(v) <= 12:
                            local.add(v)
                            nxt.append(v)
                frontier = nxt
            seen += list(local)[:per_goal]
    return seen


def main():
    rng = random.Random(0)
    report = []
    for sysname, rules, goals, consts in SYSTEMS:
        lemmas, solved = solve_all(rules, goals, consts)
        P = pieces_of(rules + lemmas)
        terms = sample_terms(goals, rules, consts)
        # 1a. fit test vs symbolic matching
        pairs = agree = positives = 0
        records = []
        for t in terms:
            x = vec(t)
            for p, sub in positions(t):
                for pc in P:
                    truth = match(pc.sock, sub) is not None
                    guess = pc.fits(x, p)
                    pairs += 1
                    agree += truth == guess
                    positives += truth
                    records.append((pc, x, p, truth))
        # 1b. join vs rewriting along proofs
        steps_total = steps_ok = 0
        for name, s, t, proof, rich in solved:
            table = {n: (l, r) for n, l, r in rich}
            seq = replay(s, proof, rich)
            for cur, nxt, (rn, d, path, sub) in zip(seq, seq[1:], proof):
                l, r = table[rn]
                sock, out = (l, r) if d == "->" else (r, l)
                pc = Piece(rn + d, sock, out)
                fresh = {v: vec(sub[v]) for v in variables(out) - variables(sock)}
                got = pc.join(vec(cur), path, fresh)
                steps_total += 1
                steps_ok += got == vec(nxt)
        report.append((sysname, len(terms), pairs, positives, agree, steps_total, steps_ok))
        # 2. compressed fit test
        coords = sorted({k for pc, x, p, _ in records for k in list(x) + list(shift(pc.S, p))})
        index = {k: i for i, k in enumerate(coords)}
        sample = rng.sample(records, min(20000, len(records)))
        pos = [r for r in records if r[3]]
        sample += pos  # make sure every true fit is tested
        for D in (32, 128, 512, 2048):
            phi = {}

            def proj(v):
                out = [0.0] * D
                for k, val in v.items():
                    if k not in phi:
                        r2 = random.Random(hash((D, index[k])))
                        phi[k] = [r2.choice((-1.0, 1.0)) for _ in range(D)]
                    row = phi[k]
                    for i in range(D):
                        out[i] += val * row[i]
                return out
            ok = tp = fn = fp = 0
            cache = {}
            for pc, x, p, truth in sample:
                key = id(x)
                if key not in cache:
                    cache[key] = proj(x)
                Sx = shift(pc.S, p)
                sv = proj(Sx)
                score = sum(a * b for a, b in zip(sv, cache[key])) / D
                guess = score > len(Sx) - 0.5          # all rigid nodes present
                rigid_truth = dot(Sx, x) == len(Sx)
                ok += guess == rigid_truth
                tp += guess and rigid_truth
                fn += (not guess) and rigid_truth
                fp += guess and not rigid_truth
            report.append((sysname, "D", D, len(sample), ok, tp, fn, fp))
    print("## Exact vectors\n")
    print("| system | terms | (piece, site) pairs | true fits | inner-product test agrees | proof steps | join = next term |")
    print("| --- | --- | --- | --- | --- | --- | --- |")
    for r in report:
        if r[1] != "D":
            print(f"| {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]} ({r[4] / r[2]:.2%}) | {r[5]} | {r[6]} ({r[6] / r[5]:.0%}) |")
    print("\n## Compressed to D random dimensions (rigid-fit test only)\n")
    print("| system | D | pairs tested | correct | missed fits | false fits |")
    print("| --- | --- | --- | --- | --- | --- |")
    for r in report:
        if r[1] == "D":
            print(f"| {r[0]} | {r[2]} | {r[3]} | {r[4] / r[3]:.2%} | {r[6]} | {r[7]} |")


if __name__ == "__main__":
    main()
