module

public import ANNS.ChapterIII.TangentEigenspaces

/-! # ANNS III.2, (139). The two normalizations of the tangent identification -/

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

def identification (e : E ≃ₗ[ℝ] H n) : H n ≃ₗ[ℂ] eigenspace e I :=
  (to10 n).toLinearEquiv.trans (frameAt e I).symm

theorem identify (v : H n) :
    frame e (identification e v).val = lift10 v := by
  have he : frameAt e I (identification e v) = to10 n v :=
    (frameAt e I).apply_symm_apply _
  exact congrArg Subtype.val he

theorem remark_1_1 (v : E) : (identification e (e v)).val =
    (1:ℂ) ⊗ₜ[ℝ] v - I ⊗ₜ[ℝ] (rotation e v) := by
  apply (frame e).injective
  rw [identify,lift10_eq,map_sub,frame_tmul,frame_tmul,rotation_apply,J_realIn,one_smul]

theorem real_intersection (v : E) :
    (1:ℂ) ⊗ₜ[ℝ] v ∈ eigenspace e I ↔ v = 0 := by
  rw [eigenspace_eq,Submodule.mem_comap,LinearEquiv.coe_coe,frame_tmul,one_smul]
  change realIn (e v) ∈ T10 n ↔ _
  rw [realIn_T10]
  exact map_eq_zero_iff _ e.injective

theorem partialZ_coordinates (v : H n) :
    frame e ((1/2 : ℂ) • (identification e v).val) = partialZ v := by
  rw [map_smul,identify]; rfl

theorem natural {D : Type} [AddCommGroup D] [Module ℝ D] (d : D ≃ₗ[ℝ] H m)
    (L : E →ₗ[ℝ] D) (c : H n →ₗ[ℂ] H m) (he : ∀ v, d (L v) = c (e v)) (v : E) :
    L.baseChange ℂ (identification e (e v)).val = (identification d (c (e v))).val := by
  have hr : L (rotation e v) = rotation d (L v) := by
    apply d.injective
    rw [he,rotation_apply,map_smul,rotation_apply,he]
  rw [← he,remark_1_1,remark_1_1,map_sub,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,hr]


end Complexification

end ANNS.ChapterIII.ComplexGeometry
