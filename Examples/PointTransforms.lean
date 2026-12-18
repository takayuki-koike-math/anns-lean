import ANNS.ChapterIII.PointTransforms

open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Modification AnalyticGeometry.Principal
open PlaneCusp

variable {R : LocRingSpC} {n : ℕ} (h : IsComplexManifold R)
    {x : R.space} (hp : h.chart.dimension x = n+1)
    {D : Weil.Divisor R} (hD : Weil.Effective D)

example : pointTotal h hp D = pointStrict h hp D +
    (multiplicity h hD x : ℤ) • single (exceptional h hp) := point_weil h hp hD

example : 0 < multiplicity h hD x ↔ x ∈ Weil.support D := positive_iff h hD x

example : Plane.totalD (single (axisPrime 1)) =
    Plane.strictD (single (axisPrime 1)) + single Plane.exc := Plane.line

example : Plane.totalD (single divisorC) =
    Plane.strictD (single divisorC) + (2 : ℤ) • single Plane.exc := Plane.cusp

example {m : ℕ} (hm : 2 ≤ m) :
    (Power.powerMap m).val.base ⁻¹' Cartier.Twist.Multiplicity.point.val =
      Cartier.Twist.Multiplicity.point.val ∧
    Cartier.toWeil Atlas.line.manifold (Power.output m) ≠ single Cartier.Twist.Multiplicity.point :=
  Power.distinction hm
