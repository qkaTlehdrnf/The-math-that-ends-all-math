import Basic
set_option linter.unusedVariables false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace Known
open Lean.Grind Fn

theorem ring0 {𝕂 : Type} [CommRing 𝕂] (x0 x1 : 𝕂) : (x0 + (-(1 : 𝕂)) * x1) = x0 + ((-(1 : 𝕂)) * x1) := by grind
theorem ring1 {𝕂 : Type} [CommRing 𝕂] (x0 x1 : 𝕂) : x0 + x1 = (x1 + x0) := by grind
theorem ring2 {𝕂 : Type} [CommRing 𝕂] (x0 x1 : 𝕂) : x0 - x1 = ((-(1 : 𝕂)) * x1 + x0) := by grind
theorem ring3 {𝕂 : Type} [CommRing 𝕂] (x0 : 𝕂) : ((-(1 : 𝕂)) * x0) = ((-(1 : 𝕂))) * x0 := by grind
theorem ring4 {𝕂 : Type} [CommRing 𝕂] (x0 : 𝕂) : ((-(1 : 𝕂))) * x0 = ((-(1 : 𝕂)) * x0) := by grind
theorem ring5 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 x3 x4 x5 : 𝕂) : (x0 - ((-(1 : 𝕂)) * x1 + (-(1 : 𝕂)) * x2 + x3)) = (((1 : 𝕂))) * (x0 - (x4 + x5)) + (((1 : 𝕂))) * (x5 - ((-(1 : 𝕂)) * x2 + x3)) + (((1 : 𝕂))) * (x4 - ((-(1 : 𝕂)) * x1)) := by grind
theorem ring6 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 x3 x4 x5 : 𝕂) (g0 : x0 = (x4 + x5)) (g1 : x5 = ((-(1 : 𝕂)) * x2 + x3)) (g2 : x4 = ((-(1 : 𝕂)) * x1)) : x0 = ((-(1 : 𝕂)) * x1 + (-(1 : 𝕂)) * x2 + x3) := by
  refine of_sub ((ring5 x0 x1 x2 x3 x4 x5).trans ?_)
  refine plus ?_ (mz _ g2)
  refine plus ?_ (mz _ g1)
  exact mz _ g0
theorem ring7 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 : 𝕂) : ((-(1 : 𝕂)) * x0 + (-(1 : 𝕂)) * x1 + x2) = ((-(1 : 𝕂)) * x0) + ((-(1 : 𝕂)) * x1 + x2) := by grind
theorem ring8 {𝕂 : Type} [CommRing 𝕂] (x0 x1 : 𝕂) : x0 + x1 = (x0 + x1) := by grind
theorem ring9 {𝕂 : Type} [CommRing 𝕂] (x0 x1 : 𝕂) : ((-(1 : 𝕂)) * x0 + x1) = ((-(1 : 𝕂)) * x0) + x1 := by grind
theorem ring10 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 : 𝕂) : (x0 - ((-(1 : 𝕂)) * x1 + x2)) = (((1 : 𝕂))) * (x0 - ((-(1 : 𝕂)) * x1 + x2)) := by grind
theorem ring11 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 : 𝕂) (g0 : x0 = ((-(1 : 𝕂)) * x1 + x2)) : x0 = ((-(1 : 𝕂)) * x1 + x2) := by
  refine of_sub ((ring10 x0 x1 x2).trans ?_)
  exact mz _ g0
theorem ring12 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : 𝕂) : (x0 - (((x1 - x2) - x3) + x4)) = (((1 : 𝕂))) * (x0 - x5) + (((1 : 𝕂))) * (x5 - (x6 + x7)) + (((1 : 𝕂))) * (x6 - ((-(1 : 𝕂)) * x8)) + (((1 : 𝕂))) * (x7 - (x9 + x1)) + ((-(1 : 𝕂))) * (x8 - x10) + (((1 : 𝕂))) * (x9 - ((-(1 : 𝕂)) * x2)) + ((-(1 : 𝕂))) * (x10 - x11) + ((-(1 : 𝕂))) * (x11 - (x12 + x3)) + ((-(1 : 𝕂))) * (x12 - ((-(1 : 𝕂)) * x4)) := by grind
theorem ring13 {𝕂 : Type} [CommRing 𝕂] (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : 𝕂) (g0 : x0 = x5) (g1 : x5 = (x6 + x7)) (g2 : x6 = ((-(1 : 𝕂)) * x8)) (g3 : x7 = (x9 + x1)) (g4 : x8 = x10) (g5 : x9 = ((-(1 : 𝕂)) * x2)) (g6 : x10 = x11) (g7 : x11 = (x12 + x3)) (g8 : x12 = ((-(1 : 𝕂)) * x4)) : x0 = (((x1 - x2) - x3) + x4) := by
  refine of_sub ((ring12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12).trans ?_)
  refine plus ?_ (mz _ g8)
  refine plus ?_ (mz _ g7)
  refine plus ?_ (mz _ g6)
  refine plus ?_ (mz _ g5)
  refine plus ?_ (mz _ g4)
  refine plus ?_ (mz _ g3)
  refine plus ?_ (mz _ g2)
  refine plus ?_ (mz _ g1)
  exact mz _ g0
/- 957. 그린 정리: rect(Dx(Q)-Dy(P)) = Iy(X1(Q))-Iy(X0(Q))-Ix(Y1(P))+Ix(Y0(P)) -/
theorem t957_0 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dx Dy X0 X1 Ix : 𝕂 → 𝕂) (Cx : 𝕂 → Prop) (P Q : 𝕂) (hIx : Integral Ix Dx X0 X1 Cx) : (Ix ((Dx Q) + (-(1 : 𝕂)) * (Dy P))) = ((Ix ((-(1 : 𝕂)) * (Dy P))) + (Ix (Dx Q))) := (hIx.add ((Dx Q) + (-(1 : 𝕂)) * (Dy P)) (Dx Q) ((-(1 : 𝕂)) * (Dy P)) (ring0 (Dx Q) (Dy P))).trans ((ring1 (Ix (Dx Q)) (Ix ((-(1 : 𝕂)) * (Dy P)))))
theorem t957_1 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dx : 𝕂 → 𝕂) (Q : 𝕂) : (Dx Q) = (Dx Q) := rfl
theorem t957_2 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dx X0 X1 Ix : 𝕂 → 𝕂) (Cx : 𝕂 → Prop) (Q : 𝕂) (hIx : Integral Ix Dx X0 X1 Cx) : (Ix (Dx Q)) = ((-(1 : 𝕂)) * (X0 Q) + (X1 Q)) := ((congrArg Ix ((t957_1 Dx Q))).symm.trans (hIx.ftc Q)).trans ((ring2 (X1 Q) (X0 Q)))
theorem t957_3 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dx Dy X0 X1 Ix : 𝕂 → 𝕂) (Cx : 𝕂 → Prop) (P : 𝕂) (hIx : Integral Ix Dx X0 X1 Cx) (side0 : Cx ((-(1 : 𝕂)))) : (Ix ((-(1 : 𝕂)) * (Dy P))) = ((-(1 : 𝕂)) * (Ix (Dy P))) := (hIx.scale ((-(1 : 𝕂)) * (Dy P)) ((-(1 : 𝕂))) (Dy P) (ring3 (Dy P)) side0).trans ((ring4 (Ix (Dy P))))
theorem t957_4 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dx Dy X0 X1 Ix : 𝕂 → 𝕂) (Cx : 𝕂 → Prop) (P Q : 𝕂) (hIx : Integral Ix Dx X0 X1 Cx) (side0 : Cx ((-(1 : 𝕂)))) : (Ix ((Dx Q) + (-(1 : 𝕂)) * (Dy P))) = ((-(1 : 𝕂)) * (Ix (Dy P)) + (-(1 : 𝕂)) * (X0 Q) + (X1 Q)) := (ring6 (Ix ((Dx Q) + (-(1 : 𝕂)) * (Dy P))) (Ix (Dy P)) (X0 Q) (X1 Q) (Ix ((-(1 : 𝕂)) * (Dy P))) (Ix (Dx Q)) (t957_0 Dx Dy X0 X1 Ix Cx P Q hIx) (t957_2 Dx X0 X1 Ix Cx Q hIx) (t957_3 Dx Dy X0 X1 Ix Cx P hIx side0))
theorem t957_5 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dx Dy X0 X1 Ix Iy : 𝕂 → 𝕂) (Cx : 𝕂 → Prop) (P Q : 𝕂) (hIx : Integral Ix Dx X0 X1 Cx) (side0 : Cx ((-(1 : 𝕂)))) : (Iy (Ix ((Dx Q) + (-(1 : 𝕂)) * (Dy P)))) = (Iy ((-(1 : 𝕂)) * (Ix (Dy P)) + (-(1 : 𝕂)) * (X0 Q) + (X1 Q))) := congrArg (fun t => Iy  t ) ((t957_4 Dx Dy X0 X1 Ix Cx P Q hIx side0))
theorem t957_6 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dy X0 X1 Y0 Y1 Ix Iy : 𝕂 → 𝕂) (Cy : 𝕂 → Prop) (P Q : 𝕂) (hIy : Integral Iy Dy Y0 Y1 Cy) : (Iy ((-(1 : 𝕂)) * (Ix (Dy P)) + (-(1 : 𝕂)) * (X0 Q) + (X1 Q))) = ((Iy ((-(1 : 𝕂)) * (Ix (Dy P)))) + (Iy ((-(1 : 𝕂)) * (X0 Q) + (X1 Q)))) := (hIy.add ((-(1 : 𝕂)) * (Ix (Dy P)) + (-(1 : 𝕂)) * (X0 Q) + (X1 Q)) ((-(1 : 𝕂)) * (Ix (Dy P))) ((-(1 : 𝕂)) * (X0 Q) + (X1 Q)) (ring7 (Ix (Dy P)) (X0 Q) (X1 Q))).trans ((ring8 (Iy ((-(1 : 𝕂)) * (Ix (Dy P)))) (Iy ((-(1 : 𝕂)) * (X0 Q) + (X1 Q)))))
theorem t957_7 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dy Y0 Y1 Ix Iy : 𝕂 → 𝕂) (Cy : 𝕂 → Prop) (P : 𝕂) (hIy : Integral Iy Dy Y0 Y1 Cy) (side1 : Cy ((-(1 : 𝕂)))) : (Iy ((-(1 : 𝕂)) * (Ix (Dy P)))) = ((-(1 : 𝕂)) * (Iy (Ix (Dy P)))) := (hIy.scale ((-(1 : 𝕂)) * (Ix (Dy P))) ((-(1 : 𝕂))) (Ix (Dy P)) (ring3 (Ix (Dy P))) side1).trans ((ring4 (Iy (Ix (Dy P)))))
theorem t957_8 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dy X0 X1 Y0 Y1 Iy : 𝕂 → 𝕂) (Cy : 𝕂 → Prop) (Q : 𝕂) (hIy : Integral Iy Dy Y0 Y1 Cy) : (Iy ((-(1 : 𝕂)) * (X0 Q) + (X1 Q))) = ((Iy ((-(1 : 𝕂)) * (X0 Q))) + (Iy (X1 Q))) := (hIy.add ((-(1 : 𝕂)) * (X0 Q) + (X1 Q)) ((-(1 : 𝕂)) * (X0 Q)) (X1 Q) (ring9 (X0 Q) (X1 Q))).trans ((ring8 (Iy ((-(1 : 𝕂)) * (X0 Q))) (Iy (X1 Q))))
theorem t957_9 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dy Ix Iy : 𝕂 → 𝕂) (P : 𝕂) (wIyIx : Swap Iy Ix) : (Iy (Ix (Dy P))) = (Ix (Iy (Dy P))) := wIyIx (Dy P)
theorem t957_10 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dy X0 Y0 Y1 Iy : 𝕂 → 𝕂) (Cy : 𝕂 → Prop) (Q : 𝕂) (hIy : Integral Iy Dy Y0 Y1 Cy) (side1 : Cy ((-(1 : 𝕂)))) : (Iy ((-(1 : 𝕂)) * (X0 Q))) = ((-(1 : 𝕂)) * (Iy (X0 Q))) := (hIy.scale ((-(1 : 𝕂)) * (X0 Q)) ((-(1 : 𝕂))) (X0 Q) (ring3 (X0 Q)) side1).trans ((ring4 (Iy (X0 Q))))
theorem t957_11 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dy : 𝕂 → 𝕂) (P : 𝕂) : (Dy P) = (Dy P) := rfl
theorem t957_12 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dy Y0 Y1 Iy : 𝕂 → 𝕂) (Cy : 𝕂 → Prop) (P : 𝕂) (hIy : Integral Iy Dy Y0 Y1 Cy) : (Iy (Dy P)) = ((-(1 : 𝕂)) * (Y0 P) + (Y1 P)) := ((congrArg Iy ((t957_11 Dy P))).symm.trans (hIy.ftc P)).trans ((ring2 (Y1 P) (Y0 P)))
theorem t957_13 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dy Y0 Y1 Ix Iy : 𝕂 → 𝕂) (Cy : 𝕂 → Prop) (P : 𝕂) (hIy : Integral Iy Dy Y0 Y1 Cy) : (Ix (Iy (Dy P))) = (Ix ((-(1 : 𝕂)) * (Y0 P) + (Y1 P))) := congrArg (fun t => Ix  t ) ((t957_12 Dy Y0 Y1 Iy Cy P hIy))
theorem t957_14 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dx X0 X1 Y0 Y1 Ix : 𝕂 → 𝕂) (Cx : 𝕂 → Prop) (P : 𝕂) (hIx : Integral Ix Dx X0 X1 Cx) : (Ix ((-(1 : 𝕂)) * (Y0 P) + (Y1 P))) = ((Ix ((-(1 : 𝕂)) * (Y0 P))) + (Ix (Y1 P))) := (hIx.add ((-(1 : 𝕂)) * (Y0 P) + (Y1 P)) ((-(1 : 𝕂)) * (Y0 P)) (Y1 P) (ring9 (Y0 P) (Y1 P))).trans ((ring8 (Ix ((-(1 : 𝕂)) * (Y0 P))) (Ix (Y1 P))))
theorem t957_15 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dx X0 X1 Y0 Ix : 𝕂 → 𝕂) (Cx : 𝕂 → Prop) (P : 𝕂) (hIx : Integral Ix Dx X0 X1 Cx) (side0 : Cx ((-(1 : 𝕂)))) : (Ix ((-(1 : 𝕂)) * (Y0 P))) = ((-(1 : 𝕂)) * (Ix (Y0 P))) := (hIx.scale ((-(1 : 𝕂)) * (Y0 P)) ((-(1 : 𝕂))) (Y0 P) (ring3 (Y0 P)) side0).trans ((ring4 (Ix (Y0 P))))
theorem t957 {𝕂 : Type} [CommRing 𝕂] [Fn 𝕂] (Dx Dy X0 X1 Y0 Y1 Ix Iy : 𝕂 → 𝕂) (Cx Cy : 𝕂 → Prop) (P Q : 𝕂)
    (hIx : Integral Ix Dx X0 X1 Cx)
    (hIy : Integral Iy Dy Y0 Y1 Cy)
    (wIyIx : Swap Iy Ix)
    (side0 : Cx ((-(1 : 𝕂))))
    (side1 : Cy ((-(1 : 𝕂)))) :
    (Iy (Ix ((Dx Q) + (-(1 : 𝕂)) * (Dy P)))) = ((((Iy (X1 Q)) - (Iy (X0 Q))) - (Ix (Y1 P))) + (Ix (Y0 P))) :=
  (ring13 (Iy (Ix ((Dx Q) + (-(1 : 𝕂)) * (Dy P)))) (Iy (X1 Q)) (Iy (X0 Q)) (Ix (Y1 P)) (Ix (Y0 P)) (Iy ((-(1 : 𝕂)) * (Ix (Dy P)) + (-(1 : 𝕂)) * (X0 Q) + (X1 Q))) (Iy ((-(1 : 𝕂)) * (Ix (Dy P)))) (Iy ((-(1 : 𝕂)) * (X0 Q) + (X1 Q))) (Iy (Ix (Dy P))) (Iy ((-(1 : 𝕂)) * (X0 Q))) (Ix (Iy (Dy P))) (Ix ((-(1 : 𝕂)) * (Y0 P) + (Y1 P))) (Ix ((-(1 : 𝕂)) * (Y0 P))) (t957_5 Dx Dy X0 X1 Ix Iy Cx P Q hIx side0) (t957_6 Dy X0 X1 Y0 Y1 Ix Iy Cy P Q hIy) (t957_7 Dy Y0 Y1 Ix Iy Cy P hIy side1) (t957_8 Dy X0 X1 Y0 Y1 Iy Cy Q hIy) (t957_9 Dy Ix Iy P wIyIx) (t957_10 Dy X0 Y0 Y1 Iy Cy Q hIy side1) (t957_13 Dy Y0 Y1 Ix Iy Cy P hIy) (t957_14 Dx X0 X1 Y0 Y1 Ix Cx P hIx) (t957_15 Dx X0 X1 Y0 Ix Cx P hIx side0))

#print axioms t957
end Known
