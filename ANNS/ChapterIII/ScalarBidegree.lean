module

public import ANNS.ChapterIII.ZeroDbarForms

/-! # ANNS III.2.17. The degree-zero summand, including at a zero-dimensional point. -/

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

def unitForm (n : ℕ) : ℂ →ₗ[ℂ] Alg n := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (1 : Alg n)

def constantPart (n : ℕ) : Alg n →ₗ[ℂ] ℂ :=
  (exteriorBasis n).coord (code (emptyIndex n) (emptyIndex n))

theorem unitForm_apply (n : ℕ) (z : ℂ) : unitForm n z = z • 1 := rfl

theorem constantPart_one : constantPart n 1 = 1 := by
  have he : (1 : Alg n) = exteriorBasis n (code (emptyIndex n) (emptyIndex n)) := by
    rw [← monomial_basis,monomial,word_zero,word_zero,mul_one]
  rw [constantPart,he,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  simp

theorem constant_unit (n : ℕ) (z : ℂ) : constantPart n (unitForm n z) = z := by
  rw [unitForm_apply,map_smul,constantPart_one,smul_eq_mul,mul_one]

theorem unitForm_type (n : ℕ) (z : ℂ) : ofType 0 0 (unitForm n z) := by
  unfold ofType
  rw [unitForm_apply,← smul_tmul,smul_eq_mul,mul_one]
  simpa only [word_zero,mul_one] using pure_mem z (0 : Fin 0 → H n) (0 : Fin 0 → H n)

theorem unit_constant {v : Alg n} (hv : ofType 0 0 v) : unitForm n (constantPart n v) = v := by
  have he : v ∈ LinearMap.range (unitForm n) := by
    let L := (TensorProduct.lid ℂ (Alg n)).toLinearMap
    have h : forms ℂ n 0 0 ≤ (LinearMap.range (unitForm n)).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,u,w,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,word_zero,word_zero,mul_one]
      exact ⟨z,(TensorProduct.lid_tmul _ _).symm⟩
    have t := h hv
    rw [Submodule.mem_comap] at t
    change TensorProduct.lid ℂ _ (1 ⊗ₜ[ℂ] v) ∈ _ at t
    rwa [TensorProduct.lid_tmul,one_smul] at t
  obtain ⟨z,rfl⟩ := he
  rw [constant_unit]

end ANNS.ChapterIII.Bidegree.WithFrame
