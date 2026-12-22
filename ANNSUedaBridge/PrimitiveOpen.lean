module

public import ANNSUedaBridge.PrimitiveGraph

/-! # ANNS IV.1.43. I.6.46 applied to the graph of the lifting problem. -/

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

variable [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
    [IsUniformAddGroup G] [ContinuousSMul ℂ G] [LocallyConvexSpace ℝ G]
    [CompleteSpace G] [FirstCountableTopology G] [T2Space F]

theorem open_proj (hc : IsClosed (V : Set E)) (h : ∀ x ∈ V,∃ y,d y = r x) :
    IsOpenMap (proj V r d) := by
  let _ : CompleteSpace V := hc.completeSpace_coe
  let _ : IsUniformAddGroup V := V.toAddSubgroup.isUniformAddGroup
  let _ : FirstCountableTopology V :=
    IsInducing.firstCountableTopology (f := V.subtype) .subtypeVal
  let _ : ContinuousSMul ℝ V := IsScalarTower.continuousSMul ℂ
  let _ : LocallyConvexSpace ℝ V := inferInstanceAs (LocallyConvexSpace ℝ (V.restrictScalars ℝ))
  let T := graph V r d
  let _ : CompleteSpace T := (defect V r d).isClosed_ker.completeSpace_coe
  let _ : IsUniformAddGroup T := T.toAddSubgroup.isUniformAddGroup
  let _ : FirstCountableTopology T :=
    IsInducing.firstCountableTopology (f := T.subtype) .subtypeVal
  let _ : ContinuousSMul ℝ T := IsScalarTower.continuousSMul ℂ
  let _ : LocallyConvexSpace ℝ T := inferInstanceAs (LocallyConvexSpace ℝ (T.restrictScalars ℝ))
  exact ANNS.FrechetOpen.isOpenMap_frechet ((proj V r d).restrictScalars ℝ) (onto V r d h)

end Lifting

end
end ANNS.ChapterIV.JetTopology
