-- Written by checks/round1/check.py (Claude agent, checking department).
-- 1. The proofs of Round1Proofs.lean again, word for word, with every axiom turned into
--    an assumption. No `axiom` is left, and a, b, p are arbitrary vectors.
-- 2. The assumptions hold for ordinary vectors with three whole-number coordinates,
--    so the seven axioms do not contradict each other.
-- 3. In that world the false cases, and the proved ones without a condition, fail,
--    so no proof of them from the seven axioms can exist.

theorem general (V R : Type) (dot : V → V → R) (vadd : V → V → V) (vneg : V → V)
    (sadd : R → R → R) (sneg : R → R) (zero : R)
    (D1 : ∀ u v w : V, (dot (vadd u v) w) = (sadd (dot u w) (dot v w)))
    (D2 : ∀ u v : V, (dot u v) = (dot v u))
    (D3 : ∀ u v : V, (dot (vneg u) v) = (sneg (dot u v)))
    (S1 : ∀ x y z : R, (sadd (sadd x y) z) = (sadd x (sadd y z)))
    (S2 : ∀ x y : R, (sadd x y) = (sadd y x))
    (S3 : ∀ x : R, (sadd x zero) = x)
    (S4 : ∀ x : R, (sadd x (sneg x)) = zero)
    (a b p : V) :
    ((dot p a) = (dot p b) → (dot p (vadd a (vneg b))) = zero) ∧
    ((dot (vadd a (vneg b)) (vadd a (vneg b))) = (dot (vadd b (vneg a)) (vadd b (vneg a)))) ∧
    ((dot a a) = (dot b b) → (dot b (vadd p (vneg b))) = zero → (dot (vadd p (vneg b)) (vadd p (vneg b))) = (dot (vadd p (vneg a)) (vadd p a))) := by
  have NEG_ZERO : (sneg zero) = zero :=
    (Eq.trans (Eq.trans (Eq.symm (S3 (sneg zero))) (Eq.symm (S2 zero (sneg zero)))) (S4 zero))
  have CANCEL : ∀ x y : R, (sadd x (sadd y (sneg x))) = y :=
    fun x y => (Eq.trans (Eq.trans (Eq.trans (Eq.trans (congrArg (fun h => (sadd x h)) (S2 y (sneg x))) (Eq.symm (S1 x (sneg x) y))) (congrArg (fun h => (sadd h y)) (S4 x))) (Eq.symm (S2 y zero))) (S3 y))
  have NEG_NEG : ∀ x : R, (sneg (sneg x)) = x :=
    fun x => (Eq.trans (Eq.trans (Eq.trans (Eq.symm (CANCEL x (sneg (sneg x)))) (congrArg (fun h => (sadd x h)) (S2 (sneg (sneg x)) (sneg x)))) (congrArg (fun h => (sadd x h)) (S4 (sneg x)))) (S3 x))
  have SUM_NEG : ∀ x y : R, (sadd (sadd x y) (sadd (sneg x) (sneg y))) = zero :=
    fun x y => (Eq.trans (Eq.trans (S1 x y (sadd (sneg x) (sneg y))) (congrArg (fun h => (sadd x h)) (CANCEL y (sneg x)))) (S4 x))
  have NEG_ADD : ∀ x y : R, (sneg (sadd x y)) = (sadd (sneg x) (sneg y)) :=
    fun x y => (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.symm (S3 (sneg (sadd x y)))) (congrArg (fun h => (sadd (sneg (sadd x y)) h)) (Eq.symm (SUM_NEG x y)))) (Eq.symm (S1 (sneg (sadd x y)) (sadd x y) (sadd (sneg x) (sneg y))))) (congrArg (fun h => (sadd h (sadd (sneg x) (sneg y)))) (S2 (sneg (sadd x y)) (sadd x y)))) (congrArg (fun h => (sadd h (sadd (sneg x) (sneg y)))) (S4 (sadd x y)))) (Eq.symm (S2 (sadd (sneg x) (sneg y)) zero))) (S3 (sadd (sneg x) (sneg y))))
  have RIGHT_ADD : ∀ u v w : V, (dot u (vadd v w)) = (sadd (dot u v) (dot u w)) :=
    fun u v w => (Eq.trans (Eq.trans (Eq.trans (D2 u (vadd v w)) (D1 v w u)) (congrArg (fun h => (sadd (dot v u) h)) (Eq.symm (D2 u w)))) (congrArg (fun h => (sadd h (dot u w))) (Eq.symm (D2 u v))))
  have RIGHT_NEG : ∀ u v : V, (dot u (vneg v)) = (sneg (dot u v)) :=
    fun u v => (Eq.trans (Eq.trans (D2 u (vneg v)) (D3 v u)) (congrArg (fun h => (sneg h)) (Eq.symm (D2 u v))))
  have SQ_ADD : ∀ u v : V, (dot (vadd u v) (vadd u v)) = (sadd (sadd (dot u u) (dot v v)) (sadd (dot u v) (dot u v))) :=
    fun u v => (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (D1 u v (vadd u v)) (congrArg (fun h => (sadd h (dot v (vadd u v)))) (RIGHT_ADD u u v))) (S1 (dot u u) (dot u v) (dot v (vadd u v)))) (congrArg (fun h => (sadd (dot u u) (sadd (dot u v) h))) (RIGHT_ADD v u v))) (congrArg (fun h => (sadd (dot u u) h)) (Eq.symm (S1 (dot u v) (dot v u) (dot v v))))) (congrArg (fun h => (sadd (dot u u) (sadd (sadd (dot u v) h) (dot v v)))) (Eq.symm (D2 u v)))) (congrArg (fun h => (sadd (dot u u) h)) (Eq.symm (S2 (dot v v) (sadd (dot u v) (dot u v)))))) (Eq.symm (S1 (dot u u) (dot v v) (sadd (dot u v) (dot u v)))))
  have SQ_SUB : ∀ u v : V, (dot (vadd u (vneg v)) (vadd u (vneg v))) = (sadd (sadd (dot u u) (dot v v)) (sneg (sadd (dot u v) (dot u v)))) :=
    fun u v => (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (SQ_ADD u (vneg v)) (congrArg (fun h => (sadd (sadd (dot u u) h) (sadd (dot u (vneg v)) (dot u (vneg v))))) (D3 v (vneg v)))) (congrArg (fun h => (sadd (sadd (dot u u) (sneg h)) (sadd (dot u (vneg v)) (dot u (vneg v))))) (RIGHT_NEG v v))) (congrArg (fun h => (sadd (sadd (dot u u) h) (sadd (dot u (vneg v)) (dot u (vneg v))))) (NEG_NEG (dot v v)))) (congrArg (fun h => (sadd (sadd (dot u u) (dot v v)) (sadd (dot u (vneg v)) h))) (RIGHT_NEG u v))) (congrArg (fun h => (sadd (sadd (dot u u) (dot v v)) (sadd h (sneg (dot u v))))) (RIGHT_NEG u v))) (congrArg (fun h => (sadd (sadd (dot u u) (dot v v)) h)) (Eq.symm (NEG_ADD (dot u v) (dot u v)))))
  have SUM_DIFF : ∀ u v : V, (dot (vadd u v) (vadd u (vneg v))) = (sadd (dot u u) (sneg (dot v v))) :=
    fun u v => (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (RIGHT_ADD (vadd u v) u (vneg v)) (congrArg (fun h => (sadd h (dot (vadd u v) (vneg v)))) (D1 u v u))) (S1 (dot u u) (dot v u) (dot (vadd u v) (vneg v)))) (congrArg (fun h => (sadd (dot u u) (sadd (dot v u) h))) (D1 u v (vneg v)))) (congrArg (fun h => (sadd (dot u u) h)) (Eq.symm (S1 (dot v u) (dot u (vneg v)) (dot v (vneg v)))))) (congrArg (fun h => (sadd (dot u u) (sadd (sadd (dot v u) h) (dot v (vneg v))))) (RIGHT_NEG u v))) (congrArg (fun h => (sadd (dot u u) (sadd (sadd h (sneg (dot u v))) (dot v (vneg v))))) (D2 v u))) (congrArg (fun h => (sadd (dot u u) (sadd h (dot v (vneg v))))) (S4 (dot u v)))) (Eq.symm (S1 (dot u u) zero (dot v (vneg v))))) (congrArg (fun h => (sadd h (dot v (vneg v)))) (S3 (dot u u)))) (congrArg (fun h => (sadd (dot u u) h)) (RIGHT_NEG v v)))
  have TWICE_DOT : ∀ u v : V, (sadd (dot u v) (dot u v)) = (sadd (dot (vadd u v) (vadd u v)) (sneg (sadd (dot u u) (dot v v)))) :=
    fun u v => (Eq.trans (Eq.trans (Eq.symm (CANCEL (sadd (dot u u) (dot v v)) (sadd (dot u v) (dot u v)))) (Eq.symm (S1 (sadd (dot u u) (dot v v)) (sadd (dot u v) (dot u v)) (sneg (sadd (dot u u) (dot v v)))))) (congrArg (fun h => (sadd h (sneg (sadd (dot u u) (dot v v))))) (Eq.symm (SQ_ADD u v))))
  have R1_T03 (H1 : (dot p a) = (dot p b)) :
    (dot p (vadd a (vneg b))) = zero :=
    (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (D2 p (vadd a (vneg b))) (D1 a (vneg b) p)) (congrArg (fun h => (sadd (dot a p) h)) (D3 b p))) (congrArg (fun h => (sadd (dot a p) (sneg h))) (D2 b p))) (congrArg (fun h => (sadd (dot a p) (sneg h))) (Eq.symm H1))) (congrArg (fun h => (sadd h (sneg (dot p a)))) (D2 a p))) (S4 (dot p a)))
  have R1_T06 :
    (dot (vadd a (vneg b)) (vadd a (vneg b))) = (dot (vadd b (vneg a)) (vadd b (vneg a))) :=
    (Eq.trans (Eq.trans (Eq.trans (Eq.trans (SQ_SUB a b) (congrArg (fun h => (sadd (sadd (dot a a) (dot b b)) (sneg (sadd (dot a b) h)))) (D2 a b))) (congrArg (fun h => (sadd h (sneg (sadd (dot a b) (dot b a))))) (Eq.symm (S2 (dot b b) (dot a a))))) (congrArg (fun h => (sadd (sadd (dot b b) (dot a a)) (sneg (sadd h (dot b a))))) (Eq.symm (D2 b a)))) (Eq.symm (SQ_SUB b a)))
  have R1_T11 (H1 : (dot a a) = (dot b b)) (H2 : (dot b (vadd p (vneg b))) = zero) :
    (dot (vadd p (vneg b)) (vadd p (vneg b))) = (dot (vadd p (vneg a)) (vadd p a)) :=
    (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (D1 p (vneg b) (vadd p (vneg b))) (congrArg (fun h => (sadd (dot p (vadd p (vneg b))) h)) (D3 b (vadd p (vneg b))))) (congrArg (fun h => (sadd (dot p (vadd p (vneg b))) (sneg h))) H2)) (congrArg (fun h => (sadd (dot p (vadd p (vneg b))) h)) NEG_ZERO)) (congrArg (fun h => (sadd (dot p (vadd p (vneg b))) h)) (Eq.symm H2))) (Eq.symm (D1 p b (vadd p (vneg b))))) (SUM_DIFF p b)) (congrArg (fun h => (sadd (dot p p) (sneg h))) (Eq.symm H1))) (Eq.symm (SUM_DIFF p a))) (Eq.symm (D2 (vadd p (vneg a)) (vadd p a))))
  exact ⟨R1_T03, R1_T06, R1_T11⟩
#print axioms general

namespace Model
abbrev V := Int × Int × Int
abbrev R := Int
def dot (u v : V) : R := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def vadd (u v : V) : V := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def vneg (u : V) : V := (-u.1, -u.2.1, -u.2.2)
def sadd (x y : R) : R := x + y
def sneg (x : R) : R := -x
def zero : R := 0

theorem D1 : ∀ u v w : V, (dot (vadd u v) w) = (sadd (dot u w) (dot v w)) :=
  by intro u v w; simp only [dot, vadd, sadd, Int.add_mul]; ac_rfl
theorem D2 : ∀ u v : V, (dot u v) = (dot v u) :=
  by intro u v; simp only [dot, Int.mul_comm]
theorem D3 : ∀ u v : V, (dot (vneg u) v) = (sneg (dot u v)) :=
  by intro u v; simp only [dot, vneg, sneg, Int.neg_mul, Int.neg_add]
theorem S1 : ∀ x y z : R, (sadd (sadd x y) z) = (sadd x (sadd y z)) :=
  Int.add_assoc
theorem S2 : ∀ x y : R, (sadd x y) = (sadd y x) :=
  Int.add_comm
theorem S3 : ∀ x : R, (sadd x zero) = x :=
  Int.add_zero
theorem S4 : ∀ x : R, (sadd x (sneg x)) = zero :=
  Int.add_right_neg

-- the proved cases, for all vectors with whole-number coordinates
theorem cases (a b p : V) :
    ((dot p a) = (dot p b) → (dot p (vadd a (vneg b))) = zero) ∧
    ((dot (vadd a (vneg b)) (vadd a (vneg b))) = (dot (vadd b (vneg a)) (vadd b (vneg a)))) ∧
    ((dot a a) = (dot b b) → (dot b (vadd p (vneg b))) = zero → (dot (vadd p (vneg b)) (vadd p (vneg b))) = (dot (vadd p (vneg a)) (vadd p a))) :=
  general V R dot vadd vneg sadd sneg zero D1 D2 D3 S1 S2 S3 S4 a b p
#print axioms cases

theorem R1_T02_false : ¬ ∀ a b p : V, (dot a a) = (dot b b) → (dot a b) = zero := by
  intro h; exact absurd (h (0, 0, 1) (0, 0, 1) (0, 0, 1) (by decide)) (by decide)
#print axioms R1_T02_false
theorem R1_T05_false : ¬ ∀ a b p : V, (sadd (dot (vadd a (vneg b)) (vadd a (vneg b))) (dot b b)) = (dot a a) := by
  intro h; exact absurd (h (0, 0, 1) (0, 0, -1) (0, 0, 1)) (by decide)
#print axioms R1_T05_false
theorem R1_T09_false : ¬ ∀ a b p : V, (sadd (dot (vadd a b) (vadd a b)) (dot (vadd a (vneg b)) (vadd a (vneg b)))) = (sadd (dot a a) (dot b b)) := by
  intro h; exact absurd (h (0, 0, 1) (0, 0, 1) (0, 0, 1)) (by decide)
#print axioms R1_T09_false
theorem R1_T12_false : ¬ ∀ a b p : V, (dot a b) = zero → (dot b p) = zero → (dot (vadd (vadd a b) p) (vadd (vadd a b) p)) = (sadd (sadd (dot a a) (dot b b)) (dot p p)) := by
  intro h; exact absurd (h (0, 0, 1) (0, 1, 0) (0, 0, 1) (by decide) (by decide)) (by decide)
#print axioms R1_T12_false
theorem R1_T03_without_H1 : ¬ ∀ a b p : V, (dot p (vadd a (vneg b))) = zero := by
  intro h; exact absurd (h (0, 0, 1) (0, 0, -1) (0, 0, 1)) (by decide)
#print axioms R1_T03_without_H1
theorem R1_T11_without_H1 : ¬ ∀ a b p : V, (dot b (vadd p (vneg b))) = zero → (dot (vadd p (vneg b)) (vadd p (vneg b))) = (dot (vadd p (vneg a)) (vadd p a)) := by
  intro h; exact absurd (h (0, 0, 1) (0, 1, 1) (0, 1, 1) (by decide)) (by decide)
#print axioms R1_T11_without_H1
theorem R1_T11_without_H2 : ¬ ∀ a b p : V, (dot a a) = (dot b b) → (dot (vadd p (vneg b)) (vadd p (vneg b))) = (dot (vadd p (vneg a)) (vadd p a)) := by
  intro h; exact absurd (h (0, 0, 1) (0, 0, 1) (0, 0, -1) (by decide)) (by decide)
#print axioms R1_T11_without_H2
end Model
