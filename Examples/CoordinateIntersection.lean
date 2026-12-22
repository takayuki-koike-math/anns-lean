import ANNS.ChapterIII.CoordinateIntersection

open ANNS.ChapterIII Bidegree ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
open Axes
open scoped TensorProduct

example : (param 0).IsProduct (divisorCurrent 0) (divisorCurrent 1) point :=
  example_2_101.1

example (S : Field (Current plane) 2)
    (hs : (param 1).IsProduct (divisorCurrent 1) (divisorCurrent 0) S) :
    S = point :=
  (product_iff one_ne_zero S).mp hs

example (φ : Test plane) : action plane point (φ ⊗ₜ[ℂ] 1) = φ 0 :=
  example_2_101.2.2.1 φ

example : pointMass Set.univ = 1 := mass

example : divisorCurrent 0 = coefficients (axis 1) :=
  lelong_poincare zero_ne_one

example : (param 0).IsProduct (divisorCurrent 0) (divisorCurrent 1)
    (d (currentDirection plane) (dc (currentDirection plane) (weightedAxis 0))) :=
  isProduct zero_ne_one
