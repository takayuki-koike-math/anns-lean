module

public import ANNS.ChapterI.StrongProductDuality

/-! # I.8.49–53. The strong dual topology for cohomology of Frechet spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.FullTestDuality

variable {Z E H F : Type*} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [ContinuousSMul ℂ Z]
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [T2Space E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [T2Space F]
    [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (g : E →L[ℂ] F) (π : g.ker →ₗ[ℂ] H) (hπ : IsQuotientMap π)
    (e : H ≃ₗ[ℂ] Module.Dual ℂ Z) (he : ∀ z, Continuous fun x ↦ e (π x) z)
    (hc : ∀ x, Continuous (e x))

def kernelStrong : H ≃L[ℂ] StrongDual ℂ Z := by
  let : CompleteSpace g.ker := g.isClosed_ker.completeSpace_coe
  let : IsUniformAddGroup g.ker := g.ker.toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology g.ker :=
    Topology.IsInducing.firstCountableTopology (f := g.ker.subtype) .subtypeVal
  let : ContinuousSMul ℝ g.ker := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ g.ker := (PolynormableSpace.withSeminorms ℂ g.ker).toLocallyConvexSpace
  exact strongEquiv π hπ e he hc

theorem kernelStrong_apply (z : Z) (x : H) :
    kernelStrong g π hπ e he hc x z = e x z := rfl

end ANNS.FullTestDuality
