module

public import ANNS.ChapterIII.ExteriorPull
public import ANNS.ChapterIII.OnePositive
public import ANNS.ChapterIII.CoordinateMinor

/-! # ANNS III.1.5–7. Positivity on coordinate (p,p)-forms and the Hermitian criterion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

variable {n p q : ℕ}

variable {κ : Type} [Fintype κ]

theorem test_iff (hn : p + q = n)
    (R : κ → Matrix (Fin p) (Fin n) ℂ) (a : Matrix κ κ ℂ) :
    SemipositiveAt q (ppForm R a) ↔ ∀ M : Matrix (Fin n) (Fin p) ℂ, 0 ≤ pullCoeff R a M := by
  subst n
  rw [semipositive_iff,Positivity.lemma_1_7]

theorem lemma_1_7_coordinates (hp : p ≤ n) (a : Matrix (Index p n) (Index p n) ℂ) :
    SemipositiveAt (n-p) (ppForm selector a) ↔
    ∀ M : Matrix (Fin n) (Fin p) ℂ, ∃ c : ℝ, 0 ≤ c ∧
      ExteriorAlgebra.map (cotangent M) (ppForm selector a) = (c:ℂ) • volume p := by
  rw [test_iff (Nat.add_sub_of_le hp)]
  simp only [nonneg_iff_coeff,pull_volume,(volume_injective _).eq_iff]

theorem semipositive_minors (hp : p ≤ n) (a : Matrix (Index p n) (Index p n) ℂ) :
    SemipositiveAt (n-p) (ppForm selector a) ↔ Semipositive hp a := by
  rw [test_iff (Nat.add_sub_of_le hp),Semipositive,Positivity.lemma_1_7]

theorem lemma_1_7_iii (hn : 1 ≤ n) {A : OneOne.Mat n} (hA : A.IsHermitian) :
    SemipositiveAt (n-1) (ppForm OneOne.singleRow A) ↔ A.PosSemidef := by
  rw [test_iff (Nat.add_sub_of_le hn),← OneOne.lemma_1_7_iii hn hA,Positivity.lemma_1_7]

theorem top_semipositive (c : ℂ) :
    SemipositiveAt 0 (c • volume n) ↔ 0 ≤ c := by
  have htest (A : Matrix (Fin 0) (Fin n) ℂ) : test A = 1 := by simp [test,pair,word_zero]
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := h 0
    rw [htest,mul_one] at he
    exact (nonneg_iff_coeff c).mpr ⟨r,hr,volume_injective n he⟩
  · intro h A
    obtain ⟨r,hr,rfl⟩ := (nonneg_iff_coeff c).mp h
    exact ⟨r,hr,by rw [htest,mul_one]⟩

end ANNS.ChapterIII.Bidegree
