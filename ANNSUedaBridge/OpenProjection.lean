module

public import ANNSUedaBridge.PrimitiveOpen

/-! # ANNS IV.1.43. Open surjections for solvable systems on closed subspaces. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

namespace Lifting
variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G]
    (V : Submodule ℂ E) (r : E →L[ℂ] F) (d : G →L[ℂ] F)

/-- The two conclusions about the projection in IV.1.35. -/
structure OpenProjection : Prop where
  isOpenMap : IsOpenMap (proj V r d)
  surjective : Surjective (proj V r d)

theorem OpenProjection.small (h : OpenProjection V r d) {W : Set G} (hw : W ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0 : V),∀ x ∈ U,∃ y ∈ W,d y = r x.val :=
  control V r d h.isOpenMap hw

variable [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
    [IsUniformAddGroup G] [ContinuousSMul ℂ G] [LocallyConvexSpace ℝ G]
    [CompleteSpace G] [FirstCountableTopology G] [T2Space F]


theorem of_closed (hc : IsClosed (V : Set E)) (h : ∀ x ∈ V,∃ y,d y = r x) :
    OpenProjection V r d := ⟨open_proj V r d hc h,onto V r d h⟩

end Lifting

end
end ANNS.ChapterIV.JetTopology
