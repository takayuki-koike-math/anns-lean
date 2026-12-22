module

public import ANNS.ChapterIII.FiberTensorOne

/-! # ANNS III.2.209 (246). Continuous restriction on the second tensor factor and pure representatives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1590000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.TensorOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4900
open Function Topology
open scoped TensorProduct
variable {E G : Type} [AddCommGroup E] [AddCommGroup G]
    [Module ℂ E] [Module ℂ G] [TopologicalSpace E] [TopologicalSpace G]
variable (v : E ≃L[ℂ] ℂ)

variable {D : Type} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
variable (f : G →L[ℂ] D)

def right (E : Type) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] (f : G →L[ℂ] D) :
    let _ := topology E G
    let _ := topology E D
    (E ⊗[ℂ] G) →L[ℂ] (E ⊗[ℂ] D) := by
  let _ := topology E G
  let _ := topology E D
  refine ⟨f.toLinearMap.lTensor E,continuous_coinduced_dom.mpr ?_⟩
  exact (pure_continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))).congr
    fun z => (LinearMap.lTensor_tmul _ _ _ _).symm

theorem right_pure (x : E) (y : G) :
    let _ := topology E G
    let _ := topology E D
    right E f (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] f y :=
  LinearMap.lTensor_tmul _ _ _ _

omit [TopologicalSpace G] in
theorem decompose (x : E ⊗[ℂ] G) : ∃ y : G, x = v.symm 1 ⊗ₜ[ℂ] y := by
  refine ⟨contract v G x,?_⟩
  rw [← contract_symm,LinearEquiv.symm_apply_apply]

theorem natural [ContinuousSMul ℂ G] [ContinuousSMul ℂ D] (x : E ⊗[ℂ] G) :
    let _ := topology E G
    let _ := topology E D
    coordinate v D (right E f x) = f (coordinate v G x) := by
  let _ := topology E G
  let _ := topology E D
  obtain ⟨y,rfl⟩ := decompose v x
  rw [right_pure,coordinate_pure,coordinate_pure,map_smul]

end ANNS.ChapterIII.FiberExpansion.TensorOne
