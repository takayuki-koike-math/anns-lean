module

public import ANNS.ChapterIII.TensorTangent

/-! # ANNS III.2, (139). The eigenspaces of the complexified real structure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.ComplexGeometry

open scoped TensorProduct ComplexConjugate Classical
open Complex ComplexTangent

namespace Complexification

variable {n m : ℕ}

variable {E : Type} [AddCommGroup E] [Module ℝ E] (e : E ≃ₗ[ℝ] H n)

def rotation (e : E ≃ₗ[ℝ] H n) : Module.End ℝ E where
  toFun v := e.symm (I • e v)
  map_add' _ _ := by rw [map_add,smul_add,map_add]
  map_smul' a v := by rw [map_smul e a v,smul_comm I a,map_smul e.symm a]; rfl

theorem rotation_apply (v : E) : e (rotation e v) = I • e v :=
  e.apply_symm_apply _

theorem rotation_square (v : E) : rotation e (rotation e v) = -v := by
  apply e.injective
  rw [rotation_apply,rotation_apply,smul_smul,I_mul_I,neg_one_smul,map_neg]

def frame (e : E ≃ₗ[ℝ] H n) : ℂ ⊗[ℝ] E ≃ₗ[ℂ] TC n :=
  (LinearEquiv.baseChange ℝ ℂ _ _ e).trans (equiv n)

theorem frame_tmul (a : ℂ) (v : E) : frame e (a ⊗ₜ[ℝ] v) = a • realIn (e v) :=
  equiv_tmul a (e v)

theorem intertwines (w : ℂ ⊗[ℝ] E) :
    frame e ((rotation e).baseChange ℂ w) = J n (frame e w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul,frame_tmul,frame_tmul,rotation_apply,map_smul,J_realIn]
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,map_add]

def eigenspace (e : E ≃ₗ[ℝ] H n) (a : ℂ) :=
  Module.End.eigenspace ((rotation e).baseChange ℂ) a

theorem eigenspace_eq (a : ℂ) : eigenspace e a =
    (Module.End.eigenspace (J n) a).comap (frame e).toLinearMap := by
  ext w
  rw [eigenspace,Module.End.mem_eigenspace_iff,Submodule.mem_comap,Module.End.mem_eigenspace_iff,
    ← (frame e).injective.eq_iff,intertwines,map_smul]
  rfl

def frameAt (a : ℂ) : eigenspace e a ≃ₗ[ℂ] Module.End.eigenspace (J n) a :=
  (LinearEquiv.ofEq _ _ (eigenspace_eq e a)).trans ((frame e).ofSubmodule' _)

theorem splitting : IsCompl (eigenspace e I) (eigenspace e (-I)) := by
  rw [eigenspace_eq,eigenspace_eq]
  exact (Submodule.orderIsoMapComap (frame e)).symm.isCompl (formula_91 n)

theorem rank : Module.finrank ℂ (eigenspace e I) = n ∧
    Module.finrank ℂ (eigenspace e (-I)) = n := by
  have r : Module.finrank ℂ (H n) = n := by simp [H]
  exact ⟨(frameAt e I).finrank_eq.trans ((to10 n).toLinearEquiv.finrank_eq.symm.trans r),
    (frameAt e (-I)).finrank_eq.trans ((to01 n).toLinearEquiv.finrank_eq.symm.trans r)⟩

end Complexification

end ANNS.ChapterIII.ComplexGeometry
