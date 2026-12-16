module

public import ANNS.ChapterII.CechLimitGauge

/-! # ANNS II.3.118. The complex universal property implies the Chapter I final topology over the reals. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation

open Topology Filter Function Set
open scoped Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [tE : TopologicalSpace E] [PolynormableSpace ℂ E] (P : StrictPresentation E)
attribute [local instance] groups modules structures
variable [Module ℝ E] [IsScalarTower ℝ ℂ E]
attribute [local instance] reals scalarTower real_smul convex stage_group


theorem real_test {B : Type*} [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [ContinuousSMul ℝ B] [LocallyConvexSpace ℝ B]
    (f : E →ₗ[ℝ] B) (h : ∀ i, Continuous (f ∘ P.embed i)) : Continuous f := by
  have := (PolynormableSpace.withSeminorms ℂ E).isTopologicalAddGroup
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt,map_zero]
  apply (nhds_hasBasis_absConvex ℝ B).tendsto_right_iff.mpr
  intro V hv
  refine P.real_neighborhood (hv.2.2.linear_preimage f) ?_
  intro i
  have hi := (h i).tendsto 0
  rw [comp_apply,map_zero,map_zero] at hi
  exact hi hv.1

theorem isFinal : StrictLF.IsFinal P.images := by
  intro t ht hc hl hs
  rw [← continuous_id_iff_le]
  refine @real_test E _ _ tE _ P _ _ E _ _ t ht hc hl (LinearMap.id (R := ℝ)) ?_
  intro i
  let : TopologicalSpace E := tE
  let f : P.stage i → P.images i := fun x ↦ ⟨P.embed i x,x,rfl⟩
  have hf : @Continuous _ _ _ (induced Subtype.val tE) f := continuous_induced_rng.mpr (P.continuous i)
  exact @Continuous.comp _ _ E _ (induced Subtype.val tE) t f (P.images i).subtype (hs i) hf

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.StrictPresentation
