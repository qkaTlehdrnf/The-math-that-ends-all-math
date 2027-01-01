"""Draw one proof as a chain of docking events (SVG).

python3 figure.py   # writes proof_right_identity.svg
Each panel is the current term as a tree. Orange nodes are the rigid
contact surface where the next piece docks; blue nodes are what the arms
of that piece grip. The label under a panel names the piece.
"""
import sys
from html import escape
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "equational"))
from terms import is_var, subst, positions, size  # noqa: E402
from theories import GROUP, GROUP_GOALS  # noqa: E402
from analyze import solve_all, replay  # noqa: E402

DX, DY, R = 46, 52, 17
ORANGE, BLUE, GREY = "#E8772E", "#3A7BD5", "#9AA0A6"


def label(t):
    if is_var(t):
        return t
    return {"*": "·", "i": "inv"}.get(t[0], t[0])


def layout(t, depth=0, x0=0.0, out=None, path=()):
    """Leaves get consecutive x slots; parents sit over their children."""
    out = [] if out is None else out
    if is_var(t) or len(t) == 1:
        out.append((path, t, x0, depth))
        return x0 + 1, x0, out
    xs, x = [], x0
    for i, a in enumerate(t[1:], 1):
        x, cx, _ = layout(a, depth + 1, x, out, path + (i,))
        xs.append(cx)
    cx = sum(xs) / len(xs)
    out.append((path, t, cx, depth))
    return x, cx, out


def roles(term, site, sock):
    """Map each node path under the site to 'rigid' or 'arm'."""
    res = {}

    def walk(pat, path):
        if is_var(pat):
            for p, _ in positions(dict(positions(term))[path], path):
                res[p] = "arm"
            return
        res[path] = "rigid"
        for i, a in enumerate(pat[1:], 1):
            walk(a, path + (i,))
    walk(sock, site)
    return res


def panel(term, ox, oy, role):
    _, _, nodes = layout(term)
    pos = {p: (ox + x * DX, oy + d * DY) for p, _, x, d in nodes}
    svg = []
    for p, _, _, _ in nodes:
        if p:
            (x1, y1), (x2, y2) = pos[p[:-1]], pos[p]
            svg.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{GREY}" stroke-width="2"/>')
    for p, t, _, _ in nodes:
        x, y = pos[p]
        r = role.get(p)
        fill = ORANGE if r == "rigid" else BLUE if r == "arm" else "#FFFFFF"
        txt = "#FFFFFF" if r else "#202124"
        svg.append(f'<circle cx="{x}" cy="{y}" r="{R}" fill="{fill}" stroke="#202124" stroke-width="1.5"/>')
        svg.append(f'<text x="{x}" y="{y + 5}" font-size="14" text-anchor="middle" fill="{txt}" font-family="sans-serif">{label(t)}</text>')
    width = (max(x for _, _, x, _ in nodes) + 1) * DX
    height = (max(d for _, _, _, d in nodes) + 1) * DY
    return svg, width, height


def main(goal_name="right identity", out="proof_right_identity.svg"):
    lemmas, solved = solve_all(GROUP, GROUP_GOALS, ["e"])
    name, s, t, proof, rich = next(x for x in solved if x[0] == goal_name)
    table = {n: (l, r) for n, l, r in rich}
    terms = replay(s, proof, rich)
    body, x, tallest, caps = [], 20, 0, []
    for k, cur in enumerate(terms):
        role, cap = {}, ("goal reached", "")
        if k < len(proof):
            rn, d, path, sub = proof[k]
            l, r = table[rn]
            sock = l if d == "->" else r
            role = roles(cur, path, sock)
            contact = sum(1 for v in role.values() if v == "rigid")
            arrow = "left to right" if d == "->" else "right to left"
            cap = (rn.replace("L:", "lemma: "), f"{arrow}, contact {contact}")
        _, tw, _ = panel(cur, 0, 0, role)
        w = max(tw, 190)
        svg, _, h = panel(cur, x + R + (w - tw) / 2, 60, role)
        body += svg
        caps.append((x + w / 2, cap))
        body.append(f'<text x="{x + w / 2}" y="30" font-size="14" text-anchor="middle" font-family="sans-serif" fill="#202124">step {k}</text>')
        tallest = max(tallest, h)
        x += w + 40
        if k < len(proof):
            body.append(f'<text x="{x - 28}" y="{60 + DY}" font-size="22" font-family="sans-serif" fill="{GREY}">→</text>')
            x += 10
    for cx, (a, b) in caps:
        y = 60 + tallest + 8
        body.append(f'<text x="{cx}" y="{y}" font-size="13" text-anchor="middle" font-family="sans-serif" fill="#202124">{escape(a)}</text>')
        body.append(f'<text x="{cx}" y="{y + 18}" font-size="13" text-anchor="middle" font-family="sans-serif" fill="#5F6368">{escape(b)}</text>')
    H = 60 + tallest + 80
    legend = (f'<circle cx="30" cy="{H - 18}" r="7" fill="{ORANGE}"/><text x="42" y="{H - 13}" font-size="13" font-family="sans-serif">rigid contact surface of the docking piece</text>'
              f'<circle cx="360" cy="{H - 18}" r="7" fill="{BLUE}"/><text x="372" y="{H - 13}" font-size="13" font-family="sans-serif">subterms gripped by its arms (variables)</text>')
    doc = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{x}" height="{H}" viewBox="0 0 {x} {H}">'
           f'<rect width="100%" height="100%" fill="#FFFFFF"/>' + "".join(body) + legend + "</svg>")
    Path(out).write_text(doc)
    print(out, len(proof), "steps")


if __name__ == "__main__":
    main()
