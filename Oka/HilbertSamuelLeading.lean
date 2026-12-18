module

public import Oka.HilbertSamuelDifferences

/-! The leading coefficient is nonnegative and, after factorial normalization, integral. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}
variable {b c : ℕ → ℕ} {P Q : Polynomial ℚ} {f : ℚ → ℚ} {t : ℚ}

def normalized (P : Polynomial ℚ) := P.leadingCoeff * (P.natDegree.factorial : ℚ)

theorem leading_nonneg (h : ∀ᶠ n : ℕ in atTop, 0 ≤ P.eval (n : ℚ)) :
    0 ≤ P.leadingCoeff := by
  by_contra! j
  have v : normalized P < 0 := mul_neg_of_neg_of_pos j
    (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have k : ∀ᶠ n : ℕ in atTop, diff P.natDegree P.eval n ≤ normalized P :=
    Eventually.of_forall fun n => (diff_top P n).le
  obtain ⟨_,t,l⟩ := (h.and (diff_decline v _ k)).exists
  exact v.not_ge (t.trans l)

theorem Law.nonneg (h : Law b P) : 0 ≤ P.leadingCoeff :=
  leading_nonneg (h.mono fun _ t => (Nat.cast_nonneg _).trans t.ge)

theorem Law.integral (h : Law b P) : ∃ m : ℕ, normalized P = (m : ℚ) := by
  obtain ⟨n,z,e⟩ := (diff_integral h P.natDegree).exists
  rw [diff_top] at e
  have l : (0 : ℚ) ≤ z := e ▸ mul_nonneg h.nonneg (Nat.cast_nonneg _)
  have t : 0 ≤ z := by exact_mod_cast l
  refine ⟨z.toNat,e.trans ?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg t]

def multiplicity (b : ℕ → ℕ) : ℕ := ⌊normalized (poly b)⌋₊

theorem Law.formula (h : Law b P) :
    (multiplicity b : ℚ) = P.leadingCoeff * (P.natDegree.factorial : ℚ) := by
  obtain ⟨m,l⟩ := h.integral
  change (↑⌊normalized (poly b)⌋₊ : ℚ) = normalized P
  rw [h.eq,l,Nat.floor_natCast]

theorem Law.positive (h : Law b P) (l : P ≠ 0) : 0 < multiplicity b := by
  rw [← Nat.cast_pos (α := ℚ),h.formula]
  exact mul_pos (lt_of_le_of_ne h.nonneg (Polynomial.leadingCoeff_ne_zero.mpr l).symm)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))
end Oka.Grauert.HilbertSamuel
