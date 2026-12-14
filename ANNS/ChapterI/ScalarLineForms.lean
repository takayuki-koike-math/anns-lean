module

public import ANNS.ChapterI.ExteriorPairing
public import Mathlib.Topology.Algebra.Module.Alternating.Topology

/-! # Duals of the trivial complex line give ordinary scalar forms

The identification evaluates the dual coefficient on the constant unit vector.
It is a continuous complex linear equivalence, also for actual tangent spaces,
which carry their native topological vector-space structure.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open Function

namespace ANNS.ScalarLineForms

def unitDualEquiv : ((Fin 1 → ℂ) →L[ℂ] ℂ) ≃L[ℂ] ℂ where
  toFun L := L (fun _ ↦ 1)
  invFun z := z • (ContinuousLinearMap.proj (0 : Fin 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv L := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : (v 0) • (fun _ : Fin 1 ↦ (1 : ℂ))=v := by
      funext i
      have hi : i=0 := Subsingleton.elim _ _
      simp only [Pi.smul_apply,smul_eq_mul,mul_one,hi]
    change L (fun _ ↦ 1)*v 0=L v
    rw [mul_comm,← smul_eq_mul,← L.map_smul,hv]
  right_inv z := by change z*1=z; exact mul_one z
  continuous_toFun := continuous_eval_const _
  continuous_invFun := continuous_id.smul continuous_const

def unitDualRealEquiv : ((Fin 1 → ℂ) →L[ℂ] ℂ) ≃L[ℝ] ℂ where
  toLinearMap := (unitDualEquiv.toContinuousLinearMap.restrictScalars ℝ).toLinearMap
  invFun := unitDualEquiv.symm
  left_inv := unitDualEquiv.symm_apply_apply
  right_inv := unitDualEquiv.apply_symm_apply
  continuous_toFun := unitDualEquiv.continuous
  continuous_invFun := unitDualEquiv.symm.continuous

variable (T κ : Type*) [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]

def scalarFormEquiv : (T [⋀^κ]→L[ℝ] ((Fin 1 → ℂ) →L[ℂ] ℂ)) ≃L[ℂ] (T [⋀^κ]→L[ℝ] ℂ) where
  toEquiv := unitDualRealEquiv.continuousAlternatingMapCongrRight.toEquiv
  map_add' := unitDualRealEquiv.continuousAlternatingMapCongrRight.map_add
  map_smul' _ _ := by ext v; rfl
  continuous_toFun := unitDualRealEquiv.continuousAlternatingMapCongrRight.continuous
  continuous_invFun := unitDualRealEquiv.continuousAlternatingMapCongrRight.symm.continuous

theorem scalarFormEquiv_apply (η : T [⋀^κ]→L[ℝ] ((Fin 1 → ℂ) →L[ℂ] ℂ)) (v : κ → T) :
    scalarFormEquiv T κ η v=η v (fun _ ↦ 1) := rfl

end ANNS.ScalarLineForms
