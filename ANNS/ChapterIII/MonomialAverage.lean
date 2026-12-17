module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import ANNS.ChapterIII.HardySup

/-! # ANNS III.1.23. Isolating a Taylor monomial by unitary rotations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical

open Hardy
variable {ι : Type} [Fintype ι]

theorem opposite_phase_lt {k l : ℕ} (h : k < l) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ t^l = -t^k := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (Nat.sub_pos_of_lt h)
  have he : ‖t‖^(l-k) = (1 : ℝ)^(l-k) := by rw [← norm_pow,ht,norm_neg,norm_one,one_pow]
  refine ⟨t,(pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : l - k ≠ 0)).mp he,?_⟩
  calc
    t^l = t^(l-k+k) := by rw [Nat.sub_add_cancel h.le]
    _ = -t^k := by rw [pow_add,ht,neg_one_mul]

theorem opposite_phase {k l : ℕ} (h : k ≠ l) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ t^l = -t^k := by
  rcases lt_or_gt_of_ne h with h|h
  · exact opposite_phase_lt h
  obtain ⟨t,ht,he⟩ := opposite_phase_lt h
  exact ⟨t,ht,by rw [he,neg_neg]⟩

def averageCoeff (j : ι) (t : ℂ) (a : ι → ℕ) (c : (ι → ℕ) → ℂ) (b : ι → ℕ) :=
  (c b + (t^(a j))⁻¹ * (c b * t^(b j))) / 2

omit [Fintype ι] in
theorem averageCoeff_self (j : ι) {t : ℂ} (ht : ‖t‖ = 1) (a : ι → ℕ)
    (c : (ι → ℕ) → ℂ) : averageCoeff j t a c a = c a := by
  have hn : t ≠ 0 := norm_ne_zero_iff.mp (ht ▸ one_ne_zero)
  unfold averageCoeff
  field_simp
  ring

omit [Fintype ι] in
theorem averageCoeff_kill (j : ι) {t : ℂ} (ht : ‖t‖ = 1) {a b : ι → ℕ}
    (h : t^(b j) = -t^(a j)) (c : (ι → ℕ) → ℂ) :
    averageCoeff j t a c b = 0 := by
  have hn : t ≠ 0 := norm_ne_zero_iff.mp (ht ▸ one_ne_zero)
  unfold averageCoeff
  rw [h]
  field_simp
  ring

theorem average_sum (j : ι) {t : ℂ} (ht : ‖t‖ = 1) (a : ι → ℕ)
    (c : (ι → ℕ) → ℂ) (T : Finset (ι → ℕ)) (x : W ι) :
    polynomialSum (averageCoeff j t a c) T x =
    (polynomialSum c T x + (t^(a j))⁻¹ *
      polynomialSum c T (diagonal (fun i ↦ if i = j then t else 1)
        (by intro i;split <;> simp [ht]) x)) / 2 := by
  unfold polynomialSum
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mono_diagonal b j t ht,averageCoeff]
  ring

end ANNS.ChapterIII.PowerSeries
