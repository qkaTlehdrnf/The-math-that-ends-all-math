"""Write the theorems (not our proofs) as Lean statements, so that Lean can confirm them independently."""
import re, sys
from statements import Reader
from theorems import T


TYPE = ["α"]


def lean(a, names=()):
    k = a[0]
    L = lambda x: lean(x, names)
    if k in ("all", "ex"):
        x = "xyzuvwpq"[len(names)] if len(names) < 8 else f"x{len(names)}"
        return f"({'∀' if k == 'all' else '∃'} {x}' : {TYPE[0]}, {lean(a[1], (x + chr(39), *names))})"
    if k == "not": return f"¬{L(a[1])}"
    if k in ("and", "or", "imp", "iff"): return f"({L(a[1])} {dict(zip(('and', 'or', 'imp', 'iff'), '∧∨→↔'))[k]} {L(a[2])})"
    if k in ("le", "eq"): return f"({L(a[1])} {'≤' if k == 'le' else '='} {L(a[2])})"
    if k == "rel": return "(" + " ".join([("mem" if a[1] == "in" else a[1]), *map(L, a[2])]) + ")"
    if k == "b": return names[a[1]]
    if k == "f": return "(" + " ".join([a[1], *map(L, a[2])]) + ")" if a[2] else a[1]
    if k == "P":
        c = a[1].const()
        return str(c) if c.denominator == 1 else f"({c.numerator} / {c.denominator})"
    return f"({L(a[1])} {k} {L(a[2])})"


def symbols(a, out):
    if a[0] in ("rel", "f"):
        out.setdefault("mem" if a[1] == "in" else a[1], (len(a[2]), a[0]))
        for x in a[2]: symbols(x, out)
    elif a[0] not in ("b", "P"):
        for x in a[1:]: symbols(x, out)
    return out


def statement(n):
    name, axioms, goal, o = T[n]
    trees = [Reader(t).formula() for _, t in axioms] + [Reader(goal).formula()]
    s = {}
    for t in trees: symbols(t, s)
    K = "K" if o.get("numbers") else "α"
    TYPE[0] = K
    head = "{K : Type} [Field K] [LinearOrder K] [OrderedRing K]" if K == "K" else "{α : Type} [Nonempty α]"
    sig = " ".join(f"({f} : {' → '.join([K] * k + ['Prop' if r == 'rel' else K])})" for f, (k, r) in s.items())
    hyps = "".join(f"\n    (h{i} : {lean(t)})" for i, t in enumerate(trees[:-1], 1))
    return f"/-- {name} -/\ntheorem t{n + 1} {head} {sig}{hyps} :\n    {lean(trees[-1])} := by\n"


# proofs written for Lean; where none is given, Lean's own search (grind) is enough
PROOF = {
    2: "exact ⟨Classical.choice inferInstance, h1 _⟩",
    7: "intro ⟨y, h⟩ x\nexact ⟨y, h x⟩",
    8: "by_cases h : ∀ y, drinks y\n· exact ⟨Classical.choice inferInstance, fun _ => h⟩\n· obtain ⟨y, hy⟩ := Classical.not_forall.mp h\n  exact ⟨y, fun k => absurd k hy⟩",
    9: "intro ⟨b, h⟩\nhave := h b\ngrind",
    10: "intro ⟨r, h⟩\nhave := h r\ngrind",
    11: "intro h\nobtain ⟨d, hd⟩ := h1\nobtain ⟨x, hx⟩ := h d\nhave := hd x\nrw [hx] at this\ngrind",
    13: "intro a b h\napply h2\ngrind",
    15: "intro x y z ⟨h, k⟩\nrw [k, h]",
    16: "intro x y h\nexact h1 _ _ (h2 _ _ h)",
    17: "intro y\nobtain ⟨z, hz⟩ := h2 y\nobtain ⟨x, hx⟩ := h1 z\nexact ⟨x, by rw [hx, hz]⟩",
    18: "exact (h2 e).symm.trans (h1 k)",
    19: "intro ⟨m, h⟩\nhave := h (m + 1)\ngrind",
    20: "intro x\nexact ⟨x + 1, by grind⟩",
    21: "intro x y h\nhave s := half_sum (x + y)\nrefine ⟨(x + y) / 2, ?_⟩\ngeneralize (x + y) / 2 = d at *\nconstructor <;> grind",
    25: "intro x ⟨h0, h⟩\nby_cases k : x ≤ 0\n· grind\n· have s := half_sum x\n  have := h (x / 2) (half_pos k)\n  generalize x / 2 = d at *\n  grind",
    26: "intro p hp q hq\nby_cases k : p ≤ q\n· exact ⟨p, by grind⟩\n· exact ⟨q, by grind⟩",
    27: "intro p q\nby_cases k : p ≤ q\n· exact ⟨q, by grind⟩\n· exact ⟨p, by grind⟩",
}
slope = """intro e he
refine ⟨e, he, fun h hh => ?_⟩
have z : %s = %s := by grind
rw [z]
have p : 0 ≤ abs h := by have := h1 h; have := h2 h; grind
have q := h5 (abs h) p %s e (by %s)
%s"""
zero = "have a := h3 0\nhave b := h1 0\ngrind"
PROOF[28] = slope % ("((c - c) - (0 * h))", "0", "0", "grind", zero)
PROOF[29] = slope % ("(((a + h) - a) - (1 * h))", "0", "0", "grind", zero)
PROOF[30] = slope % ("((((a + h) * (a + h)) - (a * a)) - ((2 * a) * h))", "h * h", "(abs h)", "grind", "have a := h4 h h\ngrind")
both = """have s := half_sum e
have p := half_pos he
generalize e / 2 = c at *
subst s
obtain ⟨%s⟩ := h3 c p
obtain ⟨%s⟩ := h4 c p
"""
PROOF[31] = "intro e he\n" + both % ("d, pd, hd", "k, pk, hk") + """obtain ⟨r, ⟨pr, r1⟩, r2⟩ := h2 d pd k pk
refine ⟨r, pr, fun h hh => ?_⟩
have u := h1 ((f (a + h) - f a) - l * h) ((g (a + h) - g a) - m * h)
have v := hd h (by clear u; grind)
have w := hk h (by clear u v; grind)
have z : ((f (a + h) - f a) - l * h) + ((g (a + h) - g a) - m * h) = (((f (a + h) + g (a + h)) - (f a + g a)) - (l + m) * h) := by
  clear u v w; grind
rw [z] at u
clear z hd hk h1 h2 h3 h4
generalize abs ((f (a + h) - f a) - l * h) = A at *
generalize abs ((g (a + h) - g a) - m * h) = B at *
generalize abs (((f (a + h) + g (a + h)) - (f a + g a)) - (l + m) * h) = C at *
grind"""
PROOF[32] = "intro e he\n" + both % ("d, hd", "k, hk") + """obtain ⟨r, r1, r2⟩ := h2 d k
refine ⟨r, fun n hn => ?_⟩
have u := h1 (s n - a) (t n - b)
have v := hd n (by clear u; grind)
have w := hk n (by clear u v; grind)
have z : (s n - a) + (t n - b) = ((s n + t n) - (a + b)) := by clear u v w; grind
rw [z] at u
clear z hd hk h1 h2 h3 h4
generalize abs (s n - a) = A at *
generalize abs (t n - b) = B at *
generalize abs ((s n + t n) - (a + b)) = C at *
grind"""

RULES = """/-
The rules behind the vectors, proved in Lean, and the theorems of theorems.py confirmed independently.
(The vector proofs themselves are checked by check.py.) Written by AI agents.
-/
open Lean.Grind

section rules
variable {α : Type} [Nonempty α] (P : α → Prop)
/-- the witness w[P]: something with P, if there is one -/
noncomputable def wit : α := Classical.epsilon P
theorem rule_open : (∃ x, P x) → P (wit P) := Classical.epsilon_spec
omit [Nonempty α] in
theorem rule_put (t : α) : P t → ∃ x, P x := fun h => ⟨t, h⟩
theorem there_is : (∃ x, P x) ↔ P (wit P) := ⟨rule_open P, rule_put P _⟩
theorem for_all : (∀ x, P x) ↔ P (wit fun x => ¬P x) :=
  ⟨fun h => h _, fun h x => Classical.byContradiction fun k => rule_open (fun x => ¬P x) ⟨x, k⟩ h⟩
end rules

section truth
/-- 1 for true, 0 for false -/
noncomputable def val (p : Prop) : Int := open Classical in if p then 1 else 0
theorem val_not (p : Prop) : val (¬p) = 1 - val p := by by_cases h : p <;> simp [val, h]
theorem val_and (p q : Prop) : val (p ∧ q) = val p * val q := by by_cases h : p <;> by_cases k : q <;> simp [val, h, k]
theorem val_or (p q : Prop) : val (p ∨ q) = val p + val q - val p * val q := by by_cases h : p <;> by_cases k : q <;> simp [val, h, k]
theorem val_imp (p q : Prop) : val (p → q) = 1 - val p + val p * val q := by by_cases h : p <;> by_cases k : q <;> simp [val, h, k]
theorem val_twice (p : Prop) : val p * val p = val p := by by_cases h : p <;> simp [val, h]
theorem val_true (p : Prop) : val p = 1 ↔ p := by by_cases h : p <;> simp [val, h]
end truth

section half
variable {K : Type} [Field K] [LinearOrder K] [OrderedRing K]
theorem half_sum (e : K) : e / 2 + e / 2 = e := by grind
theorem half_pos {e : K} (h : ¬e ≤ 0) : ¬e / 2 ≤ 0 := by
  have := half_sum e
  generalize e / 2 = d at *
  grind
end half

"""

if __name__ == "__main__":
    names = [f"t{n}" for n in range(1, len(T) + 1)]
    body = "\n".join(statement(n) + "".join("  " + l + "\n" for l in PROOF.get(n + 1, "grind").split("\n")) for n in range(len(T)))
    tail = "".join(f"#print axioms {n}\n" for n in ["there_is", "for_all", "val_imp", *names])
    open("Theorems.lean", "w").write(RULES + body + "\n" + tail)
