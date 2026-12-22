import ANNS.ChapterIII.CanonicalIndexFormula
set_option autoImplicit false
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ANNS.ChapterIII ComplexGeometry ComplexTangent Filter Set
open HolBundle KodairaEmbedding AnalyticGeometry AnalyticGeometry.CurveIndex
open CurveLocalOrder CurveMetricDual TangentIndex
open scoped Topology ComplexConjugate ContDiff

noncomputable section
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    (b : A.Pure 1) (η : Global (Tangent.cotangent b))
    (g : (Tangent.bundle b).data.Metric) {x i : X}

example (hi : x ∈ (b.coord i).source) :
    covector b η x (basisAt b i x) = localForm b η i x := evaluate_basis b η hi

example (v : (Tangent.bundle b).V x) :
    covector b η x v = g.form x v (W b η g x) := W_spec b η g x v

example (w : (Tangent.bundle b).V x) (hw : ∀ v, covector b η x v = g.form x v w) :
    w = W b η g x := W_unique b η g x w hw

example (hi : x ∈ (b.coord i).source) :
    component b i x (W b η g x) = conj (localForm b η i x / gramAt b g i x) :=
  W_component b η g hi

example : (Tangent.bundle b).data.IsSmoothSection ⊤ (fun y ↦ W b η g y.val) :=
  W_smooth b η g

example (i x : X) : dz (W10 b η g i x).val =
    (Tangent.bundle b).data.read i x (W b η g x) := W10_dz b η g i x

example (i x : X) : realIn ((Tangent.bundle b).data.read i x (V b η g x)) =
    (1/2:ℂ) • ((W10 b η g i x).val + ComplexTangent.bar (W10 b η g i x).val) :=
  V_real b η g i x

example : (Tangent.bundle b).data.IsSmoothSection ⊤ (fun y ↦ V b η g y.val) :=
  V_smooth b η g

example (x : X) : V b η g x = 0 ↔ ev (Tangent.cotangent b) x η = 0 :=
  V_zero b η g x

example (hi : x ∈ (b.coord i).source) :
    ∀ᶠ t in 𝓝 (0:ℂ), ContDiffAt ℝ ∞ (weight b g i x) t :=
  weight_smooth b g hi

example (hi : x ∈ (b.coord i).source) :
    ∀ᶠ t in 𝓝 (0:ℂ), vectorCoord b η g i x t =
      (1/2:ℂ) * conj ((localForm b η i ∘ coordPath b i x) t / weight b g i x t) :=
  vectorCoord_eq b η g hi

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] (hη : η ≠ 0)

include hη in
example (hi : x ∈ (b.coord i).source) :
    HasIndex (vectorCoord b η g i x) 0 (-(mult (Tangent.cotangent b) η x : ℤ)) :=
  real_index b η g hη hi

example (hi : x ∈ (b.coord i).source) :
    HasIndex (vectorCoord b η g i x) 0
      (-(CurveIndex.order A.manifold (A.pure_iff.mpr b)
        (weilZeros (Tangent.cotangent b) η hη) x)) := index_weil b η g hη hi

include hη in
example {j : X} (g' : (Tangent.bundle b).data.Metric)
    (hi : x ∈ (b.coord i).source) (hj : x ∈ (b.coord j).source) (n : ℤ) :
    HasIndex (vectorCoord b η g i x) 0 n ↔ HasIndex (vectorCoord b η g' j x) 0 n :=
  CurveMetricDual.invariant b η g hη g' hi hj n

example (hx : V b η g x = 0) : indexAt b η g hη x < 0 :=
  negative_at_zero b η g hη hx

variable [CompactSpace X]

omit [SecondCountableTopology X] in
example : Module.finrank ℂ (Global (Tangent.cotangent b)) = genus A := form_dimension b

example : (singularities b η hη : Set X) = {x | V b η g x = 0} :=
  singularities_eq b η g hη

example : ∑ x ∈ singularities b η hη, indexAt b η g hη x =
    -algebraicDegree b (canonicalClass b) := index_sum b η g hη

example : ∑ x ∈ singularities b η hη, indexAt b η g hη x = 2 - 2 * (genus A : ℤ) :=
  sum_as_genus b η g hη

example : ((singularities b η hη).card : ℤ) ≤ 2 * (genus A : ℤ) - 2 :=
  count_bound b η hη

example : IndexFormula b η g hη := canonical_index_formula b η g hη

example (hg : 1 < genus A) :
    ∃ (ξ : Global (Tangent.cotangent b)) (hξ : ξ ≠ 0) (k : (Tangent.bundle b).data.Metric),
      (∃ x, V b ξ k x = 0) ∧ IndexFormula b ξ k hξ := higher_genus b hg

end

#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.covector
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.localForm
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.basisAt
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.component
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.basis_component
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.basis_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.expansion
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.evaluate
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.evaluate_basis
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.gramAt
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.gram_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.dualIn
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.dualIn_spec
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.nondegenerate
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W_spec
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W_local
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W_component
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.differentialIn
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.normIn
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.normIn_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.differentialIn_good
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.display_value
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.smooth_rep
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.field
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.V
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W10
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W10_coordinates
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.W10_dz
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.V_real
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.V_component
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.V_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.V_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.realField
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.gram_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.weight
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.weight_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.weight_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.vectorCoord
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.vectorCoord_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.component_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.form_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.real_index
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.index_weil
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.index_eq_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.invariant
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.cotangent_class
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.form_dimension
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.exists_differential
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.singularities
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.singularities_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.sum_orders
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.indexAt
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.indexAt_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.indexAt_spec
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.index_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.sum_as_genus
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.negative_at_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.count_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.exists_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.sum_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.topological_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.IndexFormula
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.canonical_index_formula
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMetricDual.higher_genus
