module

public import ANNS.ChapterIII.CanonicalRealZeros

/-! # ANNS v1.2 p.517, III.2.178. Summing the winding numbers of the real field -/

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

/-- A single function of the point, determined by the winding on every
permitted small circle. The value is also defined at regular points. -/
def indexAt (x : X) : ℤ :=
  Classical.choose (show ∃ n : ℤ, HasIndex (vectorCoord b η g x x) 0 n from
    ⟨_,real_index b η g hη (b.mem x)⟩)

omit [CompactSpace X] in
theorem indexAt_eq (x : X) :
    indexAt b η g hη x = -(mult (Tangent.cotangent b) η x : ℤ) :=
  (index_eq_iff b η g hη (b.mem x) _).mp
    (Classical.choose_spec (show ∃ n : ℤ, HasIndex (vectorCoord b η g x x) 0 n from
      ⟨_,real_index b η g hη (b.mem x)⟩))

omit [CompactSpace X] in
theorem indexAt_spec (hi : x ∈ (b.coord i).source) :
    HasIndex (vectorCoord b η g i x) 0 (indexAt b η g hη x) :=
  (index_eq_iff b η g hη hi _).mpr (indexAt_eq b η g hη x)

theorem index_sum :
    ∑ x ∈ singularities b η hη, indexAt b η g hη x =
      -algebraicDegree b (canonicalClass b) := by
  rw [← sum_orders b η hη,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun x _ ↦ indexAt_eq b η g hη x)

theorem sum_as_genus :
    ∑ x ∈ singularities b η hη, indexAt b η g hη x = 2 - 2 * (genus A : ℤ) := by
  rw [index_sum,CurveIndex.canonical_degree,neg_sub]

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
