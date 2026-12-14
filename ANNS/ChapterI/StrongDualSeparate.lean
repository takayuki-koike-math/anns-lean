module

public import ANNS.ChapterI.FullDualTranspose
public import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # I.8.49–53. Separate continuity and bounded convergence -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.FullTestDuality

variable {Z E H : Type*} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [ContinuousSMul ℂ Z]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
    [AddCommGroup H] [Module ℂ H]
    (e : H ≃ₗ[ℂ] Module.Dual ℂ Z) (hc : ∀ x, Continuous (e x))

/-- The algebraic isomorphism when every functional on the right is continuous. -/
def upgrade : H ≃ₗ[ℂ] StrongDual ℂ Z where
  toFun x := ⟨e x,hc x⟩
  invFun f := e.symm f.toLinearMap
  left_inv x := e.symm_apply_apply x
  right_inv f := ContinuousLinearMap.ext fun z ↦ DFunLike.congr_fun (e.apply_symm_apply f.toLinearMap) z
  map_add' x y := ContinuousLinearMap.ext fun z ↦ DFunLike.congr_fun (map_add e x y) z
  map_smul' r x := ContinuousLinearMap.ext fun z ↦ DFunLike.congr_fun (map_smul e r x) z

/-- Separate continuity against a Frechet space gives continuity for bounded convergence. -/
theorem strong_of_separate (T : E →ₗ[ℂ] StrongDual ℂ Z)
    (ht : ∀ z, Continuous fun x ↦ T x z) : Continuous T := by
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  apply continuous_of_continuousAt_zero T
  rw [ContinuousAt,map_zero,ContinuousLinearMap.hasBasis_nhds_zero.tendsto_right_iff]
  rintro ⟨B,V⟩ ⟨hB,hV⟩
  let L : B → StrongDual ℂ E := fun z ↦
    ⟨(ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) z.val).toLinearMap.comp T,ht z.val⟩
  have hL : UniformEquicontinuous (DFunLike.coe ∘ L) := by
    apply PolynormableSpace.banach_steinhaus
    intro x
    apply (hB.image (T x)).subset
    rintro _ ⟨z,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨U,hU,hu⟩ := Metric.equicontinuousAt_iff_pair.mp (hL.equicontinuous 0) ε hε
  filter_upwards [hU] with x hx
  intro z hz
  apply hεV
  have he := hu x hx 0 (mem_of_mem_nhds hU) ⟨z,hz⟩
  change dist (T x z) (T 0 z) < ε at he
  rw [map_zero,zero_apply] at he
  exact he

end ANNS.FullTestDuality
