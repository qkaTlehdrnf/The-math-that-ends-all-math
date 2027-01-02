"""Sample proved implications from the Equational Theories Project.

python3 magma_extract.py <path to equational_theories> [n]
# writes magma.json, n = 100 per sample; magma416.json for n = 416

python3 magma_extract.py <path> fresh
# writes magma_fresh.json: 2 x 200 implications found in neither file above,
# drawn only after the searchers were final

Each one says: if law X holds for a binary operation, so does law Y.
Two random samples of n, fixed seed: implications whose Lean proof came
from the Vampire prover, and implications proved by the project's other
means (rewriting, e-graphs, brute force, by hand).
"""
import json
import random
import re
import subprocess
import sys
from pathlib import Path


def parse(s):
    toks, pos = re.findall(r"\w|◇|\(|\)", s), 0

    def atom():
        nonlocal pos
        pos += 1
        if toks[pos - 1] == "(":
            e = expr()
            pos += 1
            return e
        return [toks[pos - 1]]

    def expr():
        nonlocal pos
        e = atom()
        while pos < len(toks) and toks[pos] == "◇":
            pos += 1
            e = ["*", e, atom()]
        return e
    return expr()


def main(root, n=100):
    fresh, n = n == "fresh", 200 if n == "fresh" else int(n)
    root = Path(root)
    laws = (root / "data/equations.txt").read_text().splitlines()

    def names(path):
        out = subprocess.run(["grep", "-rhoE", r"theorem Equation[0-9]+_implies_Equation[0-9]+", path,
                              "--include=*.lean"], cwd=root, capture_output=True, text=True).stdout
        return {tuple(map(int, re.findall(r"\d+", x))) for x in out.splitlines()}
    vampire = names("equational_theories/Generated/VampireProven")
    other = names("equational_theories") - vampire
    print("vampire", len(vampire), "other", len(other))
    rng, out, old = random.Random(1 if fresh else 0), [], set()
    if fresh:
        for f in ("magma", "magma416"):
            old |= {p["name"] for p in json.load(open(Path(__file__).with_name(f + ".json")))}
    for label, group in (("vampire", vampire), ("other", other)):
        usable = sorted(p for p in group if max(p) <= len(laws) and f"{p[0]} ⇒ {p[1]}" not in old)
        for x, y in rng.sample(usable, n):
            h, g = ([parse(e) for e in laws[k - 1].split("=")] for k in (x, y))
            out.append(dict(name=f"{x} ⇒ {y}", cls=f"magma ({label})", law=h, hyps=[], goal=g))
    Path(__file__).with_name("magma_fresh.json" if fresh else "magma.json" if n == 100 else f"magma{n}.json").write_text(json.dumps(out, ensure_ascii=False, indent=0))


if __name__ == "__main__":
    main(sys.argv[1], *sys.argv[2:])
