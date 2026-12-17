module

public import ANNS.ChapterIII.ComplementaryMinor

/-! # ANNS III.1.5–7. The wedge and pullback criteria for arbitrary bidegree (p,p) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Positivity

open Complex
open scoped ComplexConjugate Classical

open Matrix Module
open scoped Matrix ComplexOrder

variable {N P Q : Type} [Fintype N] [Fintype P] [Fintype Q]
    [DecidableEq N] [DecidableEq P] [DecidableEq Q] (e : P ⊕ Q ≃ N)

variable {κ : Type} [Fintype κ]

def value (a : Matrix κ κ ℂ) (v : κ → ℂ) : ℂ :=
  ∑ j, ∑ k, a j k * v j * conj (v k)

theorem value_nonneg_mul {a : Matrix κ κ ℂ} {v : κ → ℂ} (h : 0 ≤ value a v) (r : ℂ) :
    0 ≤ value a (fun j ↦ v j * r) := by
  have he : value a (fun j ↦ v j * r) = value a v * (r * conj r) := by
    simp only [value,Finset.sum_mul,map_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [he,Complex.mul_conj]
  exact mul_nonneg h (Complex.nonneg_iff.mpr ⟨normSq_nonneg _,rfl⟩)

theorem nonneg_iff_coeff (z : ℂ) : 0 ≤ z ↔ ∃ c : ℝ, 0 ≤ c ∧ z = (c:ℂ) := by
  constructor
  · intro h
    exact ⟨z.re,(Complex.nonneg_iff.mp h).1,Complex.ext rfl (Complex.nonneg_iff.mp h).2.symm⟩
  · rintro ⟨c,hc,rfl⟩
    exact Complex.nonneg_iff.mpr ⟨hc,rfl⟩

/-- Coefficient of the standard positive volume after wedge with the q test rows.
R indexes the two decomposable covector factors and a contains the coefficients of (94). -/
def wedgeCoeff (R : κ → Matrix P N ℂ) (a : Matrix κ κ ℂ) (A : Matrix Q N ℂ) : ℂ :=
  value a (fun j ↦ (rows e (R j) A).det)

/-- Coefficient of the standard positive volume after pullback along the columns of M. -/
def pullCoeff (R : κ → Matrix P N ℂ) (a : Matrix κ κ ℂ) (M : Matrix N P ℂ) : ℂ :=
  value a (fun j ↦ (R j * M).det)

def WeaklyPositive (R : κ → Matrix P N ℂ) (a : Matrix κ κ ℂ) : Prop :=
  ∀ A : Matrix Q N ℂ, 0 ≤ wedgeCoeff e R a A

theorem lemma_1_7 (R : κ → Matrix P N ℂ) (a : Matrix κ κ ℂ) :
    WeaklyPositive e R a ↔ ∀ M : Matrix N P ℂ, 0 ≤ pullCoeff R a M := by
  constructor
  · intro h M
    by_cases hl : LinearIndependent ℂ M.col
    · obtain ⟨A,r,_,he⟩ := pull_as_wedge e M hl
      simp only [pullCoeff,he]
      exact value_nonneg_mul (h A) r
    · simp [pullCoeff,minors_zero hl,value]
  · intro h A
    by_cases hl : ∃ C : Matrix P N ℂ, (rows e C A).det ≠ 0
    · obtain ⟨C,hC⟩ := hl
      obtain ⟨M,r,_,he⟩ := wedge_as_pull e A hC
      simp only [wedgeCoeff,he]
      exact value_nonneg_mul (h M) r
    · push Not at hl
      simp [wedgeCoeff,hl,value]

theorem lemma_1_7_coeff (R : κ → Matrix P N ℂ) (a : Matrix κ κ ℂ) :
    (∀ A : Matrix Q N ℂ, ∃ c : ℝ, 0 ≤ c ∧ wedgeCoeff e R a A = (c:ℂ)) ↔
      ∀ M : Matrix N P ℂ, ∃ c : ℝ, 0 ≤ c ∧ pullCoeff R a M = (c:ℂ) := by
  simpa only [WeaklyPositive,nonneg_iff_coeff] using lemma_1_7 e R a

end ANNS.ChapterIII.Positivity
