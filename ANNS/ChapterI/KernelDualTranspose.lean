module

public import ANNS.ChapterI.FullDualTranspose

/-! # I.8.49–53. Continuous transpose on closed cycles -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.FullTestDuality

variable {Z E H F : Type*} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [T2Space F]
    [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (g : E →L[ℂ] F) (π : g.ker →ₗ[ℂ] H) (hπ : IsQuotientMap π)
    (e : H ≃ₗ[ℂ] Module.Dual ℂ Z) (he : ∀ z, Continuous fun x ↦ e (π x) z)

def kernelTranspose : Z ≃ₗ[ℂ] StrongDual ℂ H := by
  let : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  let : IsUniformAddGroup g.ker := g.ker.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology g.ker :=
    Topology.IsInducing.firstCountableTopology (f := g.ker.subtype) .subtypeVal
  let : ContinuousSMul ℝ g.ker := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ g.ker := (PolynormableSpace.withSeminorms ℂ g.ker).toLocallyConvexSpace
  exact transpose π hπ e he

theorem kernelTranspose_apply (z : Z) (x : H) :
    kernelTranspose g π hπ e he z x = e x z := rfl

end ANNS.FullTestDuality
