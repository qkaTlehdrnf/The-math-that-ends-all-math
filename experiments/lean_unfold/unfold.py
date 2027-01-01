"""Unfold the Lean proof terms of GroupPieces.lean down to axiom pieces.

python3 unfold.py                 # tables + proof_term_double_inverse.svg
(proof_terms.json comes from: lean Export.lean, see README)
"""
import json
from collections import Counter
from html import escape
from pathlib import Path

HERE = Path(__file__).resolve().parent
AXIOMS = {"G1", "G2", "G3"}
GLUE = {"Eq.trans": "join", "congrArg": "slot in", "Eq.symm": "flip"}
PRETTY = {"L_left_cancel": "i(x)·(x·y)=y", "L_e_e": "e·e=e", "L_i_i_x_e": "i(i(x))·e=x",
          "L_right_identity": "x·e=x", "L_right_inverse": "x·i(x)=e", "L_i_e": "i(e)=e",
          "L_double_inverse": "i(i(x))=x"}


def leaves(node, acc):
    if isinstance(node, str):
        return
    c = node["c"]
    if c in GLUE:
        acc["glue:" + GLUE[c]] += 1
    else:
        acc[c] += 1
    for a in node["args"]:
        leaves(a, acc)


def main():
    terms = json.loads((HERE / "proof_terms.json").read_text())
    direct = {n: Counter() for n in terms}
    for n, t in terms.items():
        leaves(t, direct[n])
    unfolded = {}

    def full(n):
        if n in unfolded:
            return unfolded[n]
        tot = Counter()
        for k, v in direct[n].items():
            if k.startswith("L_"):
                for k2, v2 in full(k).items():
                    tot[k2] += v * v2
            else:
                tot[k] += v
        unfolded[n] = tot
        return tot

    print("| theorem | pieces used directly (axioms + lemmas) | lemma chunks | axiom pieces after full unfolding | glue after full unfolding (join / slot in / flip) |")
    print("| --- | --- | --- | --- | --- |")
    for n in PRETTY:
        d, f = direct[n], full(n)
        lem = sum(v for k, v in d.items() if k.startswith("L_"))
        ax_direct = sum(v for k, v in d.items() if k in AXIOMS)
        ax_full = sum(f[k] for k in AXIOMS)
        glue = f"{f['glue:join']} / {f['glue:slot in']} / {f['glue:flip']}"
        print(f"| `{PRETTY[n]}` | {ax_direct + lem} | {lem} | {ax_full} (G1 {f['G1']}, G2 {f['G2']}, G3 {f['G3']}) | {glue} |")
    draw(terms["L_double_inverse"], terms, HERE / "proof_term_double_inverse.svg")


# ---------- drawing: the proof term as an assembled tree ----------
COL = {"axiom": "#E8772E", "lemma": "#7B4FC9", "glue": "#FFFFFF"}


def build(node, terms, depth, unfold_depth):
    """Tree for drawing. Lemma leaves are expanded `unfold_depth` levels."""
    c = node["c"]
    kids = [a for a in node["args"] if not isinstance(a, str)]
    if c.startswith("L_") and unfold_depth > 0:
        inner = build(terms[c], terms, depth, unfold_depth - 1)
        return {"label": PRETTY.get(c, c), "kind": "lemma-box", "kids": [inner]}
    kind = "glue" if c in GLUE else "lemma" if c.startswith("L_") else "axiom"
    label = GLUE.get(c, PRETTY.get(c, c))
    return {"label": label, "kind": kind,
            "kids": [build(k, terms, depth + 1, unfold_depth) for k in kids]}


def place(t, depth, x, out):
    if not t["kids"]:
        out.append((t, x, depth))
        return x + 1, x
    xs = []
    for k in t["kids"]:
        x, cx = place(k, depth + 1, x, out)
        xs.append(cx)
    cx = sum(xs) / len(xs)
    out.append((t, cx, depth))
    return x, cx


def draw(root, terms, path):
    tree = build(root, terms, 0, 1)
    nodes = []
    place(tree, 0, 0, nodes)
    DX, DY, OX, OY = 118, 62, 80, 50
    pos = {id(t): (OX + x * DX, OY + d * DY) for t, x, d in nodes}
    svg = []

    def edges(t):
        for k in t["kids"]:
            (x1, y1), (x2, y2) = pos[id(t)], pos[id(k)]
            svg.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="#9AA0A6" stroke-width="2"/>')
            edges(k)
    edges(tree)
    for t, _, _ in nodes:
        x, y = pos[id(t)]
        if t["kind"] == "glue":
            svg.append(f'<rect x="{x - 30}" y="{y - 12}" width="60" height="24" rx="12" fill="#FFFFFF" stroke="#5F6368"/>')
            svg.append(f'<text x="{x}" y="{y + 4}" font-size="12" text-anchor="middle" font-family="sans-serif" fill="#5F6368">{escape(t["label"])}</text>')
        else:
            fill = COL["axiom"] if t["kind"] == "axiom" else COL["lemma"]
            w = max(44, 8 * len(t["label"]) + 16)
            dash = ' stroke-dasharray="5 3"' if t["kind"] == "lemma-box" else ""
            svg.append(f'<rect x="{x - w / 2}" y="{y - 14}" width="{w}" height="28" rx="6" fill="{fill}" stroke="#202124"{dash}/>')
            svg.append(f'<text x="{x}" y="{y + 5}" font-size="13" text-anchor="middle" font-family="sans-serif" fill="#FFFFFF">{escape(t["label"])}</text>')
    W = max(OX * 2 + (max(x for _, x, _ in nodes)) * DX, 900)
    H = OY + (max(d for _, _, d in nodes) + 1) * DY + 40
    legend = (f'<rect x="20" y="{H - 30}" width="14" height="14" fill="{COL["axiom"]}"/><text x="40" y="{H - 18}" font-size="13" font-family="sans-serif">axiom piece</text>'
              f'<rect x="150" y="{H - 30}" width="14" height="14" fill="{COL["lemma"]}"/><text x="170" y="{H - 18}" font-size="13" font-family="sans-serif">lemma chunk (dashed = opened one level)</text>'
              f'<rect x="470" y="{H - 30}" width="30" height="14" rx="7" fill="#FFFFFF" stroke="#5F6368"/><text x="508" y="{H - 18}" font-size="13" font-family="sans-serif">glue: join (Eq.trans), slot in (congrArg), flip (Eq.symm)</text>')
    doc = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">'
           f'<rect width="100%" height="100%" fill="#FFFFFF"/>' + "".join(svg) + legend + "</svg>")
    path.write_text(doc)
    print(f"\nwrote {path.name}")


if __name__ == "__main__":
    main()
