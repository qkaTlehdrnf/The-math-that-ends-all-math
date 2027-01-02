/-
The formulas that the 1000 proofs are allowed to use, written once.

R is any commutative ring. For numbers, think of the real numbers. For calculus,
think of the ring of smooth functions; then D is the derivative, at0 and at1 are
the values at the two ends, Int is the integral between them, and so on.
`inv p` is 1/p where that makes sense, and `Ok p` says p * inv p = 1 (p is never 0).
Written by AI agents.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Known
open Lean.Grind

class Fn (R : Type) [CommRing R] where
  pi : R
  sin : R → R
  cos : R → R
  exp : R → R
  log : R → R
  sqrt : R → R
  inv : R → R
  pw : R → R → R
  IsPos : R → Prop
  IsNat : R → Prop
  sin_zero' : sin 0 = 0
  cos_zero' : cos 0 = 1
  sin_add' : ∀ q r, sin (q + r) = sin q * cos r + cos q * sin r
  cos_add' : ∀ q r, cos (q + r) = cos q * cos r - sin q * sin r
  sin_neg' : ∀ q, sin (-q) = -sin q
  cos_neg' : ∀ q, cos (-q) = cos q
  sin_half_pi : ∀ q, 2 * q = pi → sin q = 1
  cos_half_pi : ∀ q, 2 * q = pi → cos q = 0
  sin_pi_six : ∀ q, 6 * q = pi → 2 * sin q = 1
  cos_pi_six : ∀ q, 6 * q = pi → 2 * cos q = sqrt 3
  sin_pi_four : ∀ q, 4 * q = pi → 2 * sin q = sqrt 2
  cos_pi_four : ∀ q, 4 * q = pi → 2 * cos q = sqrt 2
  sin_pi_three : ∀ q, 3 * q = pi → 2 * sin q = sqrt 3
  cos_pi_three : ∀ q, 3 * q = pi → 2 * cos q = 1
  sin_sq_add_cos_sq : ∀ q, sin q ^ 2 + cos q ^ 2 = 1
  exp_zero' : exp 0 = 1
  exp_add' : ∀ q r, exp (q + r) = exp q * exp r
  exp_neg' : ∀ q, exp (-q) = inv (exp q)
  exp_log : ∀ q, IsPos q → exp (log q) = q
  log_exp : ∀ q, log (exp q) = q
  log_one' : log 1 = 0
  log_mul' : ∀ x y, IsPos x → IsPos y → log (x * y) = log x + log y
  log_inv : ∀ x, IsPos x → log (inv x) = -log x
  log_pw : ∀ x n, IsPos x → log (pw x n) = n * log x
  log_sqrt' : ∀ x, IsPos x → 2 * log (sqrt x) = log x
  sqrt_one' : sqrt 1 = 1
  sqrt_zero' : sqrt 0 = 0
  sqrt_mul' : ∀ x y, IsPos x → IsPos y → sqrt (x * y) = sqrt x * sqrt y
  sqrt_inv : ∀ x, IsPos x → sqrt (inv x) = inv (sqrt x)
  sqrt_sq' : ∀ x, IsPos x → sqrt (x ^ 2) = x
  sq_sqrt : ∀ x, IsPos x → sqrt x ^ 2 = x
  pos_ok : ∀ x, IsPos x → x * inv x = 1
  inv_of : ∀ p q, p * q = 1 → inv p = q
  inv_mul' : ∀ x y, inv (x * y) = inv x * inv y
  one_pw : ∀ n, pw 1 n = 1
  pw_zero' : ∀ x, pw x 0 = 1
  pw_one : ∀ x, IsPos x ∨ IsNat (1 : R) → pw x 1 = x
  pw_add' : ∀ x m n, IsPos x ∨ (IsNat m ∧ IsNat n) → pw x (m + n) = pw x m * pw x n
  pw_neg' : ∀ x n, IsPos x → pw x (-n) = inv (pw x n)
  mul_pw : ∀ x y n, (IsPos x ∧ IsPos y) ∨ IsNat n → pw (x * y) n = pw x n * pw y n
  inv_pw : ∀ x n, IsPos x ∨ IsNat n → pw (inv x) n = inv (pw x n)
  pw_pw' : ∀ x m n, IsPos x → pw (pw x m) n = pw x (m * n)

variable {R : Type} [CommRing R] [Fn R]
open Fn

/-- p * inv p = 1 -/
def Ok (p : R) : Prop := p * inv p = 1

/-- D is a derivative; `C c` says c is a constant for D; D x = 1. -/
structure Der (D : R → R) (C : R → Prop) (x : R) : Prop where
  const : ∀ c, C c → D c = 0
  add' : ∀ u v, D (u + v) = D u + D v
  mul' : ∀ u v, D (u * v) = D u * v + u * D v
  x : D x = 1
  sin : ∀ u, D (Fn.sin u) = Fn.cos u * D u
  cos : ∀ u, D (Fn.cos u) = -Fn.sin u * D u
  exp : ∀ u, D (Fn.exp u) = Fn.exp u * D u
  log : ∀ u, IsPos u → D (Fn.log u) = D u * Fn.inv u
  sqrt' : ∀ u, IsPos u → 2 * D (Fn.sqrt u) = D u * Fn.inv (Fn.sqrt u)
  inv : ∀ u, Ok u → D (Fn.inv u) = -D u * Fn.inv u ^ 2
  pw : ∀ u n, IsPos u → C n → D (Fn.pw u n) = n * Fn.pw u n * Fn.inv u * D u

/-- E takes the value of a function at the point x = p. -/
structure Ev (E : R → R) (C : R → Prop) (x p : R) : Prop where
  const : ∀ c, C c → E c = c
  add' : ∀ u v, E (u + v) = E u + E v
  mul' : ∀ u v, E (u * v) = E u * E v
  x : E x = p
  sin : ∀ u, E (Fn.sin u) = Fn.sin (E u)
  cos : ∀ u, E (Fn.cos u) = Fn.cos (E u)
  exp : ∀ u, E (Fn.exp u) = Fn.exp (E u)
  log : ∀ u, IsPos u → E (Fn.log u) = Fn.log (E u)
  sqrt : ∀ u, IsPos u → E (Fn.sqrt u) = Fn.sqrt (E u)
  inv : ∀ u, Ok u → E (Fn.inv u) = Fn.inv (E u)
  pw : ∀ u n, IsPos u → E (Fn.pw u n) = Fn.pw (E u) (E n)

/-- I is the integral between the points where E0 and E1 take values. -/
structure Integral (I D E0 E1 : R → R) (C : R → Prop) : Prop where
  add' : ∀ u v, I (u + v) = I u + I v
  scale' : ∀ c u, C c → I (c * u) = c * I u
  zero : I 0 = 0
  ftc : ∀ F, I (D F) = E1 F - E0 F

/-- The order of two operations does not matter. -/
def Swap (A B : R → R) : Prop := ∀ u, A (B u) = B (A u)

/-! ### Small consequences, in the shape the proofs use -/
theorem sin_zero (p : R) (h : p = 0) : sin p = 0 := by rw [h]; exact sin_zero'
theorem cos_zero (p : R) (h : p = 0) : cos p = 1 := h ▸ cos_zero'
theorem sin_add (p q r : R) (h : p = q + r) : sin p = sin q * cos r + cos q * sin r := h ▸ sin_add' q r
theorem cos_add (p q r : R) (h : p = q + r) : cos p = cos q * cos r - sin q * sin r := h ▸ cos_add' q r
theorem sin_neg (p q : R) (h : p = -q) : sin p = -sin q := h ▸ sin_neg' q
theorem cos_neg (p q : R) (h : p = -q) : cos p = cos q := h ▸ cos_neg' q
theorem sin_add_half_pi (p r i : R) (h : p = r + i) (hi : 2 * i = pi) : sin p = cos r := by
  rw [sin_add p r i h, sin_half_pi i hi, cos_half_pi i hi]; grind
theorem cos_add_half_pi (p r i : R) (h : p = r + i) (hi : 2 * i = pi) : cos p = -sin r := by
  rw [cos_add p r i h, sin_half_pi i hi, cos_half_pi i hi]; grind
theorem sin_sub_half_pi (p r i : R) (h : r = p + i) (hi : 2 * i = pi) : sin p = -cos r := by
  rw [cos_add_half_pi r p i h hi]; grind
theorem cos_sub_half_pi (p r i : R) (h : r = p + i) (hi : 2 * i = pi) : cos p = sin r :=
  (sin_add_half_pi r p i h hi).symm
theorem exp_zero (p : R) (h : p = 0) : exp p = 1 := h ▸ exp_zero'
theorem exp_add (p q r : R) (h : p = q + r) : exp p = exp q * exp r := h ▸ exp_add' q r
theorem exp_neg (p q : R) (h : p = -q) : exp p = inv (exp q) := h ▸ exp_neg' q
theorem log_one (p : R) (h : p = 1) : log p = 0 := h ▸ log_one'
theorem log_mul (p x y : R) (h : p = x * y) (hx : IsPos x) (hy : IsPos y) : log p = log x + log y := h ▸ log_mul' x y hx hy
theorem log_div (p x y : R) (h : x = p * y) (hp : IsPos p) (hy : IsPos y) : log p = log x - log y := by
  rw [h, log_mul' p y hp hy]; grind
theorem sqrt_one (p : R) (h : p = 1) : sqrt p = 1 := by rw [h]; exact sqrt_one'
theorem sqrt_zero (p : R) (h : p = 0) : sqrt p = 0 := by rw [h]; exact sqrt_zero'
theorem sqrt_mul (p x y : R) (h : p = x * y) (hx : IsPos x) (hy : IsPos y) : sqrt p = sqrt x * sqrt y := h ▸ sqrt_mul' x y hx hy
theorem sqrt_sq (p x : R) (h : p = x ^ 2) (hx : IsPos x) : sqrt p = x := h ▸ sqrt_sq' x hx
theorem sqrt_div (p x y : R) (h : x = p * y) (hp : IsPos p) (hy : IsPos y) (hs : IsPos (sqrt y)) : sqrt p = sqrt x * inv (sqrt y) := by
  have e := pos_ok (sqrt y) hs
  rw [h, sqrt_mul' p y hp hy]; grind
theorem inv_scale (p c m k : R) (h : p = c * m) (hk : c * k = 1) : inv p = inv m * k := by
  rw [h, inv_mul' c m, inv_of c k hk]; grind
theorem inv_inv (x : R) (h : Ok x) : inv (inv x) = x := inv_of _ _ (by have := h; unfold Ok at this; grind)
theorem inv_mul (p x y : R) (h : p = x * y) : inv p = inv x * inv y := h ▸ inv_mul' x y
theorem inv_clear (p e q : R) (h : q = p * e) (he : e * inv e = 1) : inv p = e * inv q := by
  rw [h, inv_mul' p e]; grind
theorem ok_pow (d : R) (k : Nat) (h : Ok d) : d ^ k * inv (d ^ k) = 1 := by
  have e : d ^ k * inv d ^ k = 1 := by
    induction k with
    | zero => grind
    | succ k ih => unfold Ok at h; rw [Semiring.pow_succ, Semiring.pow_succ]; grind
  rw [inv_of _ _ e]; exact e
theorem pw_zero (x n : R) (h : n = 0) : pw x n = 1 := h ▸ pw_zero' x
theorem pw_add (x n a b : R) (h : n = a + b) (s : IsPos x ∨ (IsNat a ∧ IsNat b)) : pw x n = pw x a * pw x b := h ▸ pw_add' x a b s
theorem pw_succ (x n a : R) (h : n = a + 1) (s : IsPos x ∨ (IsNat a ∧ IsNat (1 : R))) : pw x n = pw x a * x := by
  rw [h, pw_add' x a 1 s, pw_one x (s.elim .inl fun t => .inr t.2)]
theorem pw_pred (x n a : R) (h : a = n + 1) (s : IsPos x ∨ (IsNat n ∧ IsNat (1 : R))) (hx : Ok x) : pw x n = pw x a * inv x := by
  unfold Ok at hx
  rw [pw_succ x a n h s]; grind
theorem pw_neg (x n a : R) (h : n = -a) (s : IsPos x) : pw x n = inv (pw x a) := h ▸ pw_neg' x a s
theorem mul_pw' (p x y n : R) (h : p = x * y) (s : (IsPos x ∧ IsPos y) ∨ IsNat n) : pw p n = pw x n * pw y n := h ▸ mul_pw x y n s
theorem pw_pw (x m n k : R) (h : k = m * n) (s : IsPos x) : pw (pw x m) n = pw x k := h ▸ pw_pw' x m n s

section
variable {D E E0 E1 I : R → R} {C : R → Prop} {x a : R}
theorem Der.add (h : Der D C x) (p u v : R) (e : p = u + v) : D p = D u + D v := e ▸ h.add' u v
theorem Der.mul (h : Der D C x) (p u v : R) (e : p = u * v) : D p = D u * v + u * D v := e ▸ h.mul' u v
theorem Der.scale (h : Der D C x) (p c v : R) (e : p = c * v) (hc : C c) : D p = c * D v := by
  rw [e, h.mul' c v, h.const c hc]; grind
theorem Der.zero (h : Der D C x) : D 0 = 0 := by
  have e := h.mul' 0 0
  have z : (0 : R) * 0 = 0 := by grind
  rw [z] at e; grind
theorem Ev.add (h : Ev E C x a) (p u v : R) (e : p = u + v) : E p = E u + E v := e ▸ h.add' u v
theorem Ev.mul (h : Ev E C x a) (p u v : R) (e : p = u * v) : E p = E u * E v := e ▸ h.mul' u v
theorem Integral.add (h : Integral I D E0 E1 C) (p u v : R) (e : p = u + v) : I p = I u + I v := e ▸ h.add' u v
theorem Integral.scale (h : Integral I D E0 E1 C) (p c v : R) (e : p = c * v) (hc : C c) : I p = c * I v := e ▸ h.scale' c v hc
end

/-! ### Adding up vectors: a sum of multiples of things that are 0 is 0 -/
omit [Fn R] in theorem mz {l r : R} (q : R) (e : l = r) : q * (l - r) = 0 := by rw [e]; grind
omit [Fn R] in theorem plus {a b : R} (h : a = 0) (k : b = 0) : a + b = 0 := by rw [h, k]; grind
omit [Fn R] in theorem of_sub {a b : R} (h : a - b = 0) : a = b := by grind
omit [Fn R] in theorem is_zero {a b n : R} (h : a = b) (e : n = a - b) : n = 0 := by rw [e, h]; grind
omit [Fn R] in theorem halve {l t h : R} (hh : 2 * h = 1) (e : 2 * l = t) : l = h * t := by
  have : l = 2 * h * l := by rw [hh]; grind
  rw [this, ← e]; grind
omit [Fn R] in theorem cancel {a d i : R} (k : Nat) (h : d * i = 1) (e : a * d ^ k = 0) : a = 0 := by
  have t : d ^ k * i ^ k = 1 := by
    induction k with
    | zero => grind
    | succ k ih => rw [Semiring.pow_succ, Semiring.pow_succ]; grind
  have : a = a * d ^ k * i ^ k := by grind
  rw [this, e]; grind
end Known
