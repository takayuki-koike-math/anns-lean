module

public import ANNS.ChapterIII.ComplexFrame
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # ANNS III.2, (139). Identifying the actual scalar extension with the x and y frame -/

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

def realFrame (n : ℕ) : H n →ₗ[ℝ] TC n where
  toFun := realIn
  map_add' u v := by ext j <;> simp [realIn]
  map_smul' a u := by ext j <;> simp [realIn]

def extend (n : ℕ) : ℂ ⊗[ℝ] H n →ₗ[ℂ] TC n := (realFrame n).liftBaseChange ℂ

theorem extend_tmul (a : ℂ) (v : H n) : extend n (a ⊗ₜ[ℝ] v) = a • realIn v :=
  LinearMap.liftBaseChange_tmul _ _ _ _

def join (x y : Fin n → ℝ) : H n := fun i ↦ ⟨x i,y i⟩

theorem surjective (n : ℕ) : Function.Surjective (extend n) := by
  rintro ⟨x,y⟩
  refine ⟨(1:ℂ) ⊗ₜ[ℝ] join (re ∘ x) (re ∘ y) + I ⊗ₜ[ℝ] join (im ∘ x) (im ∘ y),?_⟩
  rw [map_add,extend_tmul,extend_tmul,one_smul]
  ext j <;> apply Complex.ext <;> simp [join,realIn]

theorem size (n : ℕ) : Module.finrank ℂ (ℂ ⊗[ℝ] H n) = Module.finrank ℂ (TC n) := by
  rw [Module.finrank_baseChange,← Module.finrank_mul_finrank ℝ ℂ (H n),
    Complex.finrank_real_complex,Module.finrank_prod,two_mul]

def equiv (n : ℕ) : ℂ ⊗[ℝ] H n ≃ₗ[ℂ] TC n :=
  LinearEquiv.ofBijective (extend n)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (size n)).mpr (surjective n),
      surjective n⟩

theorem equiv_tmul (a : ℂ) (v : H n) : equiv n (a ⊗ₜ[ℝ] v) = a • realIn v :=
  extend_tmul a v

end Complexification

end ANNS.ChapterIII.ComplexGeometry
