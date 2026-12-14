module

public import ANNS.ChapterI.FullDualProduct
public import ANNS.ChapterI.AlgebraicPairingConsequences

/-! # I.8.49–53. The continuous transpose of a duality presented by Frechet cycles -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.FullTestDuality

open Topology
variable {Z E H : Type*} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] [FirstCountableTopology E]
    [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
    (π : E →ₗ[ℂ] H) (hπ : IsQuotientMap π) (e : H ≃ₗ[ℂ] Module.Dual ℂ Z)
    (he : ∀ z, Continuous fun x ↦ e (π x) z)

def toContinuous : Z →ₗ[ℂ] StrongDual ℂ H where
  toFun z := ⟨e.toLinearMap.flip z,hπ.continuous_iff.mpr (he z)⟩
  map_add' x y := ContinuousLinearMap.ext fun w ↦ map_add (e w) x y
  map_smul' r x := ContinuousLinearMap.ext fun w ↦ map_smul (e w) r x

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [CompleteSpace E] [FirstCountableTopology E] in
include hπ he in
theorem separated : T2Space H := by
  let f : H → Z → ℂ := fun x z ↦ e x z
  have hf : Injective f := fun _ _ h ↦ e.injective (LinearMap.ext (congrFun h))
  exact T2Space.of_injective_continuous hf
    (continuous_pi fun z ↦ (toContinuous π hπ e he z).continuous)

/-- With its given quotient topology, H has continuous dual exactly Z. -/
def transpose : Z ≃ₗ[ℂ] StrongDual ℂ H := by
  refine LinearEquiv.ofBijective (toContinuous π hπ e he) ⟨?_,?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply (AlgebraicPairing.right_zero e _).mp
    intro w
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun h w
  · intro T
    obtain ⟨z,hz⟩ := represents π hπ.surjective e he T.toLinearMap (T.continuous.comp hπ.continuous)
    exact ⟨z,ContinuousLinearMap.ext fun w ↦ (hz w).symm⟩

theorem transpose_apply (z : Z) (x : H) : transpose π hπ e he z x = e x z := rfl

end ANNS.FullTestDuality
