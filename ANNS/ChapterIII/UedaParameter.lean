module

public import ANNS.ChapterIII.UedaQuotientMetric

/-! # ANNS III.2.204. Continuous parametrization and compactness of a unitary coset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X)
  (e : Class X ℝ ≃ₗ[ℝ] E) {D : ℝ} (hD : Larger e.toLinearMap D)

def coset (z : Class X Torus) : Set (Class X Torus) :=
  {x | x - z ∈ Set.range (onClass X turn)}

def parameter (z : Class X Torus) (u : E) : Class X Torus :=
  z + onClass X turn (e.symm u)

omit [CompactSpace X] [T2Space X] in
theorem mem_coset (z : Class X Torus) : z ∈ coset z :=
  ⟨0,by rw [map_zero,sub_self]⟩

omit [CompactSpace X] [T2Space X] in
theorem parameter_range (z : Class X Torus) : Set.range (parameter e z) = coset z := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨e.symm u,by unfold parameter; abel⟩
  rintro ⟨u,h⟩
  exact ⟨e u,by rw [parameter,e.symm_apply_apply,h]; abel⟩

theorem parameter_continuous (z : Class X Torus) :
    letI := unitaryMetric A e hD
    Continuous (parameter e z) := by
  let := unitaryMetric A e hD
  have h : LipschitzWith 1 (parameter e z) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one,one_mul,dist_eq_norm_sub,norm_sub_rev]
    change quotientDistance e.toLinearMap D _ _ ≤ _
    rw [parameter,parameter,distance_add_left,quotientDistance,← map_sub]
    refine (quotient_le _ _ _).trans ?_
    change ‖e (e.symm v - e.symm u)‖ ≤ _
    rw [map_sub,e.apply_symm_apply,e.apply_symm_apply]
  exact h.continuous

theorem compact_coset (z : Class X Torus) :
    letI := unitaryMetric A e hD
    IsCompact (coset z) := by
  let := unitaryMetric A e hD
  let := finite_dimension A
  let := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let := FiniteDimensional.proper ℝ E
  obtain ⟨M,h⟩ := bounded_lifts A e.toLinearMap
  have eq : coset z = parameter e z '' Metric.closedBall 0 M := by
    apply Set.Subset.antisymm
    · rintro x ⟨u,hu⟩
      obtain ⟨v,hv,hb⟩ := h u
      refine ⟨e v,?_,?_⟩
      · rw [Metric.mem_closedBall,dist_zero_right]
        exact hb
      rw [parameter,e.symm_apply_apply,hv,hu]
      abel
    rw [← parameter_range e]
    exact Set.image_subset_range _ _
  rw [eq]
  exact (isCompact_closedBall _ _).image (parameter_continuous A e hD z)

end ANNS.ChapterIII.UedaEstimate.Cech
