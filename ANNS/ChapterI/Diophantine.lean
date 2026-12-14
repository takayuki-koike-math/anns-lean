module

public import ANNS.ChapterI.Polynomials
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # ANNS I.1.6: the Diophantine condition and Liouville's approximation bound -/

@[expose] public section

namespace ANNS.ChapterI

/-- ANNS Definition I.1.6. The lower bound for the minimum over integers is written as
a lower bound for every integer; positive denominators are natural numbers. -/
def Diophantine (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ τ : ℝ, 1 < τ ∧ ∀ q : ℕ, 0 < q → ∀ m : ℤ,
    C / (q : ℝ) ^ τ ≤ |(q : ℝ) * α - m|

/-- Numbered entry point for ANNS Definition I.1.6. -/
abbrev definition_1_6 := Diophantine

/-- The observation immediately after ANNS Definition I.1.6. -/
theorem Diophantine.irrational {α : ℝ} (h : Diophantine α) : Irrational α := by
  obtain ⟨C,hC,τ,_,h⟩ := h
  by_contra hα
  obtain ⟨r,hr⟩ := exists_rat_of_not_irrational hα
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hb := h r.den r.pos r.num
  have hz : (r.den : ℝ) * α - r.num = 0 := by
    rw [hr,Rat.cast_def]
    field_simp
    ring
  rw [hz,abs_zero] at hb
  have hp := div_pos hC (Real.rpow_pos_of_pos hq τ)
  linarith

/-- The consequence of Theorem I.1.4 stated just before Definition I.1.6.
No minimal-polynomial hypothesis is required. -/
theorem diophantine_of_irrational_root {α : ℝ} (hα : Irrational α)
    (p : Polynomial ℤ) (hp : p ≠ 0)
    (hroot : (p.map (algebraMap ℤ ℝ)).eval α = 0) : Diophantine α := by
  obtain ⟨C,hC,h⟩ := theorem_1_4 hα p hp hroot
  refine ⟨C,hC,(p.natDegree+2 : ℕ),?_,?_⟩
  · exact_mod_cast (show 1 < p.natDegree+2 by omega)
  · intro q hq m
    rw [Real.rpow_natCast]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hpows : (q : ℝ)^p.natDegree ≤ (q : ℝ)^(p.natDegree+2) :=
      pow_le_pow_right₀ hq1 (Nat.le_add_right _ _)
    have hnorm : |(q : ℝ)*α-m| = (q : ℝ)*|α-(m : ℝ)/q| := by
      calc
        |(q : ℝ)*α-m| = |(q : ℝ)*(α-(m : ℝ)/q)| := by
          congr 1
          field_simp
        _ = |(q : ℝ)| * |α-(m : ℝ)/q| := abs_mul _ _
        _ = (q : ℝ)*|α-(m : ℝ)/q| := by rw [abs_of_pos hq0]
    rw [hnorm]
    calc
      C / (q : ℝ)^(p.natDegree+2) ≤ C / (q : ℝ)^p.natDegree :=
        div_le_div_of_nonneg_left hC.le (pow_pos hq0 _) hpows
      _ ≤ |α-(m : ℝ)/q| := h m q hq
      _ ≤ (q : ℝ)*|α-(m : ℝ)/q| := le_mul_of_one_le_left (abs_nonneg _) hq1

/-- Every algebraic irrational real number is Diophantine, as asserted in ANNS I.1. -/
theorem diophantine_of_algebraic_irrational {α : ℝ}
    (hα : Irrational α) (ha : IsAlgebraic ℤ α) : Diophantine α := by
  obtain ⟨p,hp,hpa⟩ := ha
  apply diophantine_of_irrational_root hα p hp
  simpa only [Polynomial.aeval_def, Polynomial.eval_map] using hpa

end ANNS.ChapterI
