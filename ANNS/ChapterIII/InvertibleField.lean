module

public import ANNS.ChapterIII.ConnectionEquivalence

/-! # ANNS III.2.19. Pointwise invertibility gives a smooth inverse, also in rank zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

theorem unit_scalar (f : Scalar U) :
    IsUnit f ↔ ∀ x : U, f.val x.val ≠ 0 := by
  refine ⟨fun h x ↦ (h.map (atPoint x)).ne_zero,fun h ↦ ?_⟩
  have hd : ContDiffOn ℝ ∞ (fun y ↦ (f.val y)⁻¹) U :=
    fun z hz ↦ ((scalar_smooth f hz).inv (h ⟨z,hz⟩)).contDiffWithinAt
  refine isUnit_iff_exists_inv.mpr ⟨ofSmooth _ hd,scalar_ext fun z hz ↦ ?_⟩
  change f.val z * (ofSmooth _ hd).val z = (oneScalar U).val z
  rw [(ofSmooth_eq _ hd hz).eq_of_nhds,one_value hz]
  exact mul_inv_cancel₀ (h ⟨z,hz⟩)

def evalM (x : U) (r : ℕ) :
    Functions U r r →+* Matrix (Fin r) (Fin r) ℂ :=
  (atPoint x).toRingHom.mapMatrix

theorem evalM_apply (x : U) (M : Functions U r r) (i j : Fin r) :
    evalM x r M i j = (M i j).val x.val := rfl

theorem functions_ext {M N : Functions U r r}
    (h : ∀ x : U, evalM x r M = evalM x r N) : M = N :=
  Matrix.ext fun i j ↦ scalar_ext fun z hz ↦
    congrArg (fun L ↦ L i j) (h ⟨z,hz⟩)

theorem unit_matrix (M : Functions U r r) :
    IsUnit M ↔ ∀ x : U, IsUnit (evalM x r M) := by
  refine ⟨fun h x ↦ h.map _,fun h ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det,unit_scalar]
  intro z
  change (atPoint z).toRingHom M.det ≠ 0
  rw [RingHom.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (h z)).ne_zero

theorem include_left {M : Functions U r r} (h : IsUnit M) :
    includeM U r M⁻¹ * includeM U r M = 1 := by
  rw [← map_mul,M.nonsing_inv_mul ((M.isUnit_iff_isUnit_det).mp h),map_one]

theorem include_right {M : Functions U r r} (h : IsUnit M) :
    includeM U r M * includeM U r M⁻¹ = 1 := by
  rw [← map_mul,M.mul_nonsing_inv ((M.isUnit_iff_isUnit_det).mp h),map_one]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
