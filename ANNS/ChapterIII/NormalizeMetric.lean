module

public import ANNS.ChapterIII.UnitaryNormalForm

/-! # ANNS III.1.8, equation (97). Normalization at a point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.OneOne

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

theorem diagonal_normalize {γ : Fin n → ℝ} (hp : ∀ j, 0 < γ j) :
    pull (diagonal fun j ↦ (γ j : ℂ))
      (diagonal fun j ↦ ((Real.sqrt (γ j))⁻¹ : ℝ)) = (1 : Mat n) := by
  let d : Fin n → ℂ := fun j ↦ ((Real.sqrt (γ j))⁻¹ : ℝ)
  have hs : (diagonal d).map star = diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [h,d]
  change pull _ (diagonal d) = _
  rw [pull_eq,diagonal_transpose,hs,diagonal_mul_diagonal,diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  change ((Real.sqrt (γ i))⁻¹ : ℝ) * (γ i : ℂ) * ((Real.sqrt (γ i))⁻¹ : ℝ) = _
  have hn : Real.sqrt (γ i) ≠ 0 := (Real.sqrt_pos.mpr (hp i)).ne'
  norm_cast
  field_simp
  nlinarith [Real.sq_sqrt (hp i).le]

theorem isUnit_of_pull_one {U : Mat n} (he : pull A U = 1) : IsUnit U := by
  have hd : Aᵀ.det * U.det ≠ 0 := by
    by_contra hv
    have he' := congrArg Matrix.det he
    rw [pull,det_transpose,det_mul,det_mul,mul_assoc,hv,mul_zero,det_one] at he'
    exact zero_ne_one he'
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd))

theorem formula_97 (hA : A.PosDef) :
    ∃ U : Mat n, IsUnit U ∧ pull A U = 1 := by
  obtain ⟨U,γ,h,hp,_⟩ := lemma_1_8 hA.isHermitian
  have he := diagonal_normalize (hp hA)
  rw [← h,← pull_mul] at he
  exact ⟨_,isUnit_of_pull_one he,he⟩

end ANNS.ChapterIII.OneOne
