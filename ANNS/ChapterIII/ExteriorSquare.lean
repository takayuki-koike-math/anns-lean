module

public import ANNS.ChapterIII.BigradedWords

/-! # ANNS III.1.10. Anticommutation on exterior words with arbitrary commuting coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct

variable {M : Type} [AddCommGroup M] [Module ℂ M]

abbrev Field (M : Type) [AddCommGroup M] [Module ℂ M] (n : ℕ) := M ⊗[ℂ] Alg n

def basisGen (s : Side) (i : Fin n) := gen s (Pi.single i 1)

/-- Wedge the constant basis covector on the left and differentiate its coefficient. -/
def derive (s : Side) (D : Fin n → Module.End ℂ M) : Module.End ℂ (Field M n) :=
  ∑ i, TensorProduct.map (D i) (LinearMap.mulLeft ℂ (basisGen s i))

theorem derive_simple (s : Side) (D : Fin n → Module.End ℂ M) (a : M) (v : Alg n) :
    derive s D (a ⊗ₜ[ℂ] v) = ∑ i, D i a ⊗ₜ[ℂ] (basisGen s i * v) := by
  simp [derive,LinearMap.sum_apply]

theorem mixed_simple (s t : Side) (D E : Fin n → Module.End ℂ M)
    (hc : ∀ i j a, D i (E j a) = E j (D i a)) (a : M) (v : Alg n) :
    derive s D (derive t E (a ⊗ₜ[ℂ] v)) + derive t E (derive s D (a ⊗ₜ[ℂ] v)) = 0 := by
  simp only [derive_simple,map_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [hc,← tmul_add,← mul_assoc,← mul_assoc,← add_mul]
  simp [basisGen,gen_swap]

theorem mixed (s t : Side) (D E : Fin n → Module.End ℂ M)
    (hc : ∀ i j a, D i (E j a) = E j (D i a)) (w : Field M n) :
    derive s D (derive t E w) + derive t E (derive s D w) = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul a v => exact mixed_simple s t D E hc a v
  | add a b ha hb =>
    simp only [map_add]
    rw [add_add_add_comm,ha,hb,add_zero]

theorem square (s : Side) (D : Fin n → Module.End ℂ M)
    (hc : ∀ i j a, D i (D j a) = D j (D i a)) (w : Field M n) :
    derive s D (derive s D w) = 0 := by
  have h := mixed s s D D hc w
  rw [← two_smul ℂ,smul_eq_zero] at h
  exact h.resolve_left (by norm_num)

end ANNS.ChapterIII.Bidegree
