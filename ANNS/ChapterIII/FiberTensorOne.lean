module

public import ANNS.ChapterIII.KazamaCompactTVS

/-! # ANNS III.2.209 (246). The topology on the tensor product with a one-dimensional first factor, independent of the coordinate. -/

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

/-- The quotient topology of pure tensors. With a one-dimensional first factor
it agrees with the topology transported along every continuous coordinate. -/
abbrev topology (E G : Type) [AddCommGroup E] [AddCommGroup G]
    [Module ℂ E] [Module ℂ G] [TopologicalSpace E] [TopologicalSpace G] :
    TopologicalSpace (E ⊗[ℂ] G) :=
  TopologicalSpace.coinduced (fun p : E × G => p.1 ⊗ₜ[ℂ] p.2) inferInstance

def contract (G : Type) [AddCommGroup G] [Module ℂ G] : (E ⊗[ℂ] G) ≃ₗ[ℂ] G :=
  (v.toLinearEquiv.rTensor G).trans (TensorProduct.lid ℂ G)

omit [TopologicalSpace G] in
theorem contract_pure (x : E) (y : G) : contract v G (x ⊗ₜ[ℂ] y) = v x • y := by
  rw [contract,LinearEquiv.trans_apply,LinearEquiv.rTensor_tmul,TensorProduct.lid_tmul]
  rfl

omit [TopologicalSpace G] in
theorem contract_symm (y : G) : (contract v G).symm y = v.symm 1 ⊗ₜ[ℂ] y := by
  apply (contract v G).injective
  rw [LinearEquiv.apply_symm_apply,contract_pure,v.apply_symm_apply,one_smul]

theorem pure_continuous :
    let _ := topology E G
    Continuous (fun p : E × G => p.1 ⊗ₜ[ℂ] p.2) :=
  continuous_coinduced_rng

variable [ContinuousSMul ℂ G]

def coordinate (G : Type) [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    [ContinuousSMul ℂ G] :
    let _ := topology E G
    (E ⊗[ℂ] G) ≃L[ℂ] G := by
  let _ := topology E G
  refine ⟨contract v G,continuous_coinduced_dom.mpr ?_,?_⟩
  · exact ((v.continuous.comp continuous_fst).smul continuous_snd).congr
      fun z => (contract_pure v z.1 z.2).symm
  · exact (pure_continuous.comp ((continuous_const (y := v.symm 1)).prodMk continuous_id)).congr
      fun y => (contract_symm v y).symm

theorem coordinate_pure (x : E) (y : G) :
    let _ := topology E G
    coordinate v G (x ⊗ₜ[ℂ] y) = v x • y :=
  contract_pure v x y

include v in
theorem tvs [IsTopologicalAddGroup G] :
    let _ := topology E G
    IsTopologicalAddGroup (E ⊗[ℂ] G) ∧ ContinuousSMul ℂ (E ⊗[ℂ] G) := by
  let _ := topology E G
  exact Kazama.Suspension.induced_tvs (contract v G).toLinearMap
    (coordinate v G).toHomeomorph.isEmbedding

end ANNS.ChapterIII.FiberExpansion.TensorOne
