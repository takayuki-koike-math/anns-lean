module

public import ANNS.ChapterIII.CanonicalVectorSum

/-! # ANNS v1.2 p.517, III.2.178. The signed order formula and topological genus -/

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

omit [CompactSpace X] in
theorem negative_at_zero (hx : V b η g x = 0) : indexAt b η g hη x < 0 := by
  have hp : mult (Tangent.cotangent b) η x ≠ 0 := by
    intro he
    exact (mult_zero_iff b (Tangent.cotangent b) η hη x).mp he ((V_zero b η g x).mp hx)
  rw [indexAt_eq]
  omega

theorem count_bound :
    ((singularities b η hη).card : ℤ) ≤ 2 * (genus A : ℤ) - 2 := by
  have h := zeros_card_le b (Tangent.cotangent b) η hη
  rw [cotangent_class,CurveIndex.canonical_degree] at h
  exact h

include hη in
theorem exists_zero (hg : 1 < genus A) : ∃ x : X, V b η g x = 0 := by
  by_contra! hn
  have he := (nowhere_iff b (Tangent.cotangent b) η hη).mp
    (fun x hx ↦ hn x ((V_zero b η g x).mpr hx))
  rw [cotangent_class,CurveIndex.canonical_degree] at he
  omega

theorem sum_analytic (p : X → X) (hp : ∀ x, x ∈ (b.coord (p x)).source) :
    ∑ x ∈ singularities b η hη, indexAt b η g hη x =
      -∑ x ∈ singularities b η hη,
        ((analyticOrderAt (localForm b η (p x) ∘ coordPath b (p x) x) 0).toNat : ℤ) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change indexAt b η g hη x = -((analyticOrderAt
    (coefficient (Tangent.cotangent b) η (p x) ∘ coordPath b (p x) x) 0).toNat : ℤ)
  rw [indexAt_eq,coefficient_order b (Tangent.cotangent b) η hη (j:=p x)
    (hp x) (hp x),ENat.toNat_natCast]

open ANNS.AlgebraicTopology
open scoped ContinuousMap

theorem topological_sum {q : ℕ} (e : X ≃ₕ Cell.Surface.Model q) :
    ∑ x ∈ singularities b η hη, indexAt b η g hη x = 2 - 2 * (q : ℤ) := by
  rw [sum_as_genus,genus_eq b e]

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
