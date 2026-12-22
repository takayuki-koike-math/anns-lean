import ANNS.ChapterIII.CurveCoordinateSum
set_option autoImplicit false
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TopologicalSpace Filter Set ANNS.ChapterIII ComplexGeometry ComplexTangent
open HolBundle KodairaEmbedding AnalyticGeometry AnalyticGeometry.CurveIndex
open CurveLocalOrder
open scoped Topology ENat Weierstrass
noncomputable section

example (a : Oka.HolGerm (H 1)) : VanishingOrder.pointOrder a = VanishingOrder.radial a axis :=
  axis_order a

example (p : H 1) {f : H 1 → ℂ} (hf : AnalyticAt ℂ f p) :
    VanishingOrder.pointOrder (Oka.germAt f p hf) =
      analyticOrderAt (f ∘ scalarLine p) 0 := at_center hf

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    (b : A.Pure 1) {i x : X} (L : HolBundle.Object A 1) (s : Global L) {j : L.data.I}

example (hi : x ∈ (b.coord i).source) : coordPath b i x 0 = x := coordPath_zero b hi

example (hi : x ∈ (b.coord i).source) :
    ∀ᶠ z in 𝓝 (0:ℂ), coordPath b i x z ∈ (b.coord i).source ∧
      b.coord i (coordPath b i x z) 0 = z + b.coord i x 0 := coordPath_chart b hi

example (hi : x ∈ (b.coord i).source) {U : Opens X} (hx : x ∈ U)
    (t : A.Ring U) (f : X → ℂ) (he : ∀ p : U, t.val p = f p.val) :
    VanishingOrder.pointOrder (QuotientCoherence.germAt A.object hx t) =
      analyticOrderAt (f ∘ coordPath b i x) 0 := stalk_order b hi hx t f he

example (hi : x ∈ (b.coord i).source) (hj : x ∈ L.data.U j) :
    orderAt L s x = analyticOrderAt (coefficient L s j ∘ coordPath b i x) 0 :=
  local_order b L s hi hj

include b in
example (x : X) : orderAt L s x = 0 ↔ ev L x s ≠ 0 := order_zero_iff b L s x

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] (hs : s ≠ 0)

include b hs in
example (x : X) : orderAt L s x ≠ ⊤ := order_finite b L s hs x

example : lineOf A.manifold (weilZeros L s hs) = Line.cl L := class_zeros L s hs

example (y : X) : CurveIndex.order A.manifold (A.pure_iff.mpr b) (weilZeros L s hs) y =
    (mult L s y : ℤ) := weil_order b L s hs y

include hs in
example (hi : x ∈ (b.coord i).source) (hj : x ∈ L.data.U j) :
    analyticOrderAt (coefficient L s j ∘ coordPath b i x) 0 = mult L s x :=
  coefficient_order b L s hs hi hj

variable [CompactSpace X]

example : (zeros b L s hs : Set X) = {y | ev L y s = 0} := zeros_coe b L s hs

example : ∑ x ∈ zeros b L s hs, (mult L s x : ℤ) = algebraicDegree b (Line.cl L) :=
  mult_sum b L s hs

example (p : X → X) (q : X → L.data.I) (hp : ∀ x, x ∈ (b.coord (p x)).source)
    (hq : ∀ x, x ∈ L.data.U (q x)) :
    ∑ x ∈ zeros b L s hs,
      ((analyticOrderAt (coefficient L s (q x) ∘ coordPath b (p x) x) 0).toNat : ℤ) =
        algebraicDegree b (Line.cl L) := analytic_sum b L s hs p q hp hq

example : ((zeros b L s hs).card : ℤ) ≤ algebraicDegree b (Line.cl L) :=
  zeros_card_le b L s hs

include hs in
example : (∀ x, ev L x s ≠ 0) ↔ algebraicDegree b (Line.cl L) = 0 :=
  nowhere_iff b L s hs

end
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.param_open
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.preconnected

#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.axis
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.ray_scale
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.radial_minimum
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.axis_order
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.scalarLine
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.scalarLine_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.scalarLine_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.at_center
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.rangeChart
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.chartParam
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.parameter_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.parameter_order
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.coordPath
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.coordPath_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.coordPath_near
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.coordPath_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.coordPath_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.stalk_order
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.exponent_point
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.point_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.family_order
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.secOf
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.secOf_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.family
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.equation
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.coefficient
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.equation_read
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.coefficient_good
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.coefficient_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.orderAt
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.local_order
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.order_zero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.divSection
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.weilZeros
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.class_zeros
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.mult
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.order_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.mult_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.weil_order
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.coefficient_order
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.zeros
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.mult_zero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.mem_zeros
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.zeros_coe
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.mult_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.degree_nonneg
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.analytic_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.zeros_card_le
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder.nowhere_iff
