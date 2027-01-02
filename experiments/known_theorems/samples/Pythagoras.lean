import Basic
set_option linter.unusedVariables false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace Known
open Lean.Grind Fn

theorem ring0 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 x3 x4 x5 : 𝕂) : (x0 * x1 + (-(1 : 𝕂)) * x0 * x2 + x3 * x4 + (-(1 : 𝕂)) * x3 * x5 + (-(1 : 𝕂)) * x1 * x2 + (-(1 : 𝕂)) * x4 * x5 + x2 ^ (2 : Nat) + x5 ^ (2 : Nat)) = ((((0 : 𝕂)) + ((x0 + (-x2)) * (x1 + (-x2)))) + ((x3 + (-x5)) * (x4 + (-x5)))) - ((0 : 𝕂)) := by grind
theorem ring1 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 x3 x4 x5 : 𝕂) : (((((0 : 𝕂)) + ((x0 + (-x1)) * (x0 + (-x1)))) + ((x2 + (-x3)) * (x2 + (-x3)))) - (((((0 : 𝕂)) + ((x0 + (-x4)) * (x0 + (-x4)))) + ((x2 + (-x5)) * (x2 + (-x5)))) + ((((0 : 𝕂)) + ((x1 + (-x4)) * (x1 + (-x4)))) + ((x3 + (-x5)) * (x3 + (-x5)))))) = ((-(2 : 𝕂))) * ((x0 * x1 + (-(1 : 𝕂)) * x0 * x4 + x2 * x3 + (-(1 : 𝕂)) * x2 * x5 + (-(1 : 𝕂)) * x1 * x4 + (-(1 : 𝕂)) * x3 * x5 + x4 ^ (2 : Nat) + x5 ^ (2 : Nat)) - ((0 : 𝕂))) := by grind
theorem ring2 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 x3 x4 x5 : 𝕂) (g0 : (x0 * x1 + (-(1 : 𝕂)) * x0 * x4 + x2 * x3 + (-(1 : 𝕂)) * x2 * x5 + (-(1 : 𝕂)) * x1 * x4 + (-(1 : 𝕂)) * x3 * x5 + x4 ^ (2 : Nat) + x5 ^ (2 : Nat)) = ((0 : 𝕂))) : ((((0 : 𝕂)) + ((x0 + (-x1)) * (x0 + (-x1)))) + ((x2 + (-x3)) * (x2 + (-x3)))) = (((((0 : 𝕂)) + ((x0 + (-x4)) * (x0 + (-x4)))) + ((x2 + (-x5)) * (x2 + (-x5)))) + ((((0 : 𝕂)) + ((x1 + (-x4)) * (x1 + (-x4)))) + ((x3 + (-x5)) * (x3 + (-x5))))) := by
  refine of_sub ((ring1 x0 x1 x2 x3 x4 x5).trans ?_)
  exact mz _ g0
/- 396. 피타고라스 정리: d2(A,B) = d2(A,C)+d2(B,C)   (when dot(A-C,B-C)) -/
theorem t396_0 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Ax Ay Bx By Cx Cy : 𝕂) (h0_0 : ((((0 : 𝕂)) + ((Ax + (-Cx)) * (Bx + (-Cx)))) + ((Ay + (-Cy)) * (By + (-Cy)))) = ((0 : 𝕂))) : (Ax * Bx + (-(1 : 𝕂)) * Ax * Cx + Ay * By + (-(1 : 𝕂)) * Ay * Cy + (-(1 : 𝕂)) * Bx * Cx + (-(1 : 𝕂)) * By * Cy + Cx ^ (2 : Nat) + Cy ^ (2 : Nat)) = ((0 : 𝕂)) := is_zero h0_0 (ring0 Ax Bx Cx Ay By Cy)
theorem t396 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Ax Ay Bx By Cx Cy : 𝕂)
    (h0_0 : ((((0 : 𝕂)) + ((Ax + (-Cx)) * (Bx + (-Cx)))) + ((Ay + (-Cy)) * (By + (-Cy)))) = ((0 : 𝕂))) :
    ((((0 : 𝕂)) + ((Ax + (-Bx)) * (Ax + (-Bx)))) + ((Ay + (-By)) * (Ay + (-By)))) = (((((0 : 𝕂)) + ((Ax + (-Cx)) * (Ax + (-Cx)))) + ((Ay + (-Cy)) * (Ay + (-Cy)))) + ((((0 : 𝕂)) + ((Bx + (-Cx)) * (Bx + (-Cx)))) + ((By + (-Cy)) * (By + (-Cy))))) :=
  (ring2 Ax Bx Ay By Cx Cy (t396_0 Ax Ay Bx By Cx Cy h0_0))

#print axioms t396
end Known
