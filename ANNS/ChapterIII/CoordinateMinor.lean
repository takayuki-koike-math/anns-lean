module

public import ANNS.ChapterIII.DeterminantTest

/-! # ANNS III.1.5–7. Increasing multi-indices and the coefficient of the positive volume -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Positivity

open Complex
open scoped ComplexConjugate Classical

open Matrix
open scoped Matrix ComplexOrder
variable {n p : ℕ}

abbrev Index (p n : ℕ) := Fin p ↪o Fin n

def split (hp : p ≤ n) : Fin p ⊕ Fin (n-p) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hp))

def selector (J : Index p n) : Matrix (Fin p) (Fin n) ℂ :=
  (1 : Matrix (Fin n) (Fin n) ℂ).submatrix J id

theorem selector_mul (J : Index p n) (M : Matrix (Fin n) (Fin p) ℂ) :
    selector J * M = M.submatrix J id := by
  rw [selector,← submatrix_id_id M,← submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.one_mul,submatrix_id_id]

/-- ANNS III.1.5 at the point whose coefficient matrix in (94) is a. -/
def Semipositive (hp : p ≤ n) (a : Matrix (Index p n) (Index p n) ℂ) : Prop :=
  WeaklyPositive (split hp) selector a

theorem lemma_1_7_minors (hp : p ≤ n) (a : Matrix (Index p n) (Index p n) ℂ) :
    Semipositive hp a ↔ ∀ M : Matrix (Fin n) (Fin p) ℂ,
      ∃ c : ℝ, 0 ≤ c ∧ value a (fun J ↦ (M.submatrix J id).det) = (c:ℂ) := by
  simp only [Semipositive,lemma_1_7,pullCoeff,selector_mul,nonneg_iff_coeff]

end ANNS.ChapterIII.Positivity
