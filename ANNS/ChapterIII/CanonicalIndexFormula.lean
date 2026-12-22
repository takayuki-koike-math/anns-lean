module

public import ANNS.ChapterIII.CanonicalVectorGenus

/-! # ANNS v1.2 p.517, III.2.178. The index equality of III.2.178 for a compact Riemann surface -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

open Set Filter ANNS.ChapterIII
open scoped Topology Classical ENat
namespace ANNS.ChapterIII.ComplexGeometry.CurveMetricDual

open ComplexTangent TopologicalSpace Atlas HolBundle HolBundle.Presentation KodairaEmbedding
open CurveLocalOrder
open scoped ContDiff ComplexConjugate ComplexOrder
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    (η : Global (Tangent.cotangent b)) (g : (Tangent.bundle b).data.Metric)
    {i x : X}



open AnalyticGeometry AnalyticGeometry.CurveIndex
open TangentIndex
variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (hη : η ≠ 0)

attribute [local instance] CurveIndex.carrierCompact
variable [CompactSpace X]

/-- The equality between the index sum and the negative degree uses the zero
divisor of the form. The Euler characteristic value uses formula (219). -/
structure IndexFormula : Prop where
  pairing : ∀ x v, covector b η x v = g.form x v (W b η g x)
  dual_smooth : (Tangent.bundle b).data.IsSmoothSection ⊤ (fun y ↦ W b η g y.val)
  real_coordinate : ∀ i x, realIn ((Tangent.bundle b).data.read i x (V b η g x)) =
    (1/2:ℂ) • ((W10 b η g i x).val + ComplexTangent.bar (W10 b η g i x).val)
  real_smooth : (Tangent.bundle b).data.IsSmoothSection ⊤ (fun y ↦ V b η g y.val)
  support : (singularities b η hη : Set X) = {x | V b η g x = 0}
  winding : ∀ i x, x ∈ (b.coord i).source →
    HasIndex (vectorCoord b η g i x) 0 (indexAt b η g hη x)
  order : ∀ x, indexAt b η g hη x = -(mult (Tangent.cotangent b) η x : ℤ)
  degree : (∑ x ∈ singularities b η hη, indexAt b η g hη x) =
    -algebraicDegree b (canonicalClass b)
  euler : (∑ x ∈ singularities b η hη, indexAt b η g hη x) = 2 - 2 * (genus A : ℤ)

theorem canonical_index_formula : IndexFormula b η g hη :=
  ⟨W_spec b η g,W_smooth b η g,V_real b η g,V_smooth b η g,
    singularities_eq b η g hη,fun _ _ hi ↦ indexAt_spec b η g hη hi,
    indexAt_eq b η g hη,index_sum b η g hη,sum_as_genus b η g hη⟩

/-- Neither a metric nor a nonzero differential is part of the input. -/
theorem higher_genus (hg : 1 < genus A) :
    ∃ (ξ : Global (Tangent.cotangent b)) (hξ : ξ ≠ 0) (k : (Tangent.bundle b).data.Metric),
      (∃ x, V b ξ k x = 0) ∧ IndexFormula b ξ k hξ := by
  obtain ⟨ξ,hξ⟩ := exists_differential b (by omega)
  obtain ⟨k⟩ := (Tangent.bundle b).data.metric_exists_countable
  exact ⟨ξ,hξ,k,exists_zero b ξ k hξ hg,canonical_index_formula b ξ k hξ⟩

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
