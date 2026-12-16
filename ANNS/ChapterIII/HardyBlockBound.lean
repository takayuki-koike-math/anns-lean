module

public import ANNS.ChapterIII.HardyMultilinear
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # ANNS III.1.27, formula (130). Evaluation estimates for homogeneous blocks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

theorem norm_monomials_sum (v : W ι) (k : ℕ) :
    ∑ a ∈ indices ι k, (multi a : ℝ) * ‖mono a v‖ ^ 2 = (‖v‖^2)^k := by
  simp_rw [mono_norm]
  rw [← multinomial,← EuclideanSpace.norm_sq_eq]

theorem block_scale (c : (ι → ℕ) → ℂ) (k : ℕ) (r : ℝ) :
    energy r (block c k) = r ^ (2 * Fintype.card ι - 1) * ((r^2)^k * energy 1 (block c k)) := by
  rw [energy,energy,one_pow,one_mul]
  simp_rw [one_smul,← Complex.coe_smul,block_smul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,mul_pow]
  rw [integral_const_mul,← pow_mul (|r|),Nat.mul_comm k,pow_mul,sq_abs]

variable [Nonempty ι]

theorem sphereArea_pos {r : ℝ} (hr : 0 < r) : 0 < sphereArea ι r :=
  mul_pos (pow_pos hr _) (area_pos _)

omit [Nonempty ι] in
theorem block_at_one (c : (ι → ℕ) → ℂ) (k : ℕ) :
    energy 1 (block c k) = ∑ a ∈ indices ι k, ‖c a‖ ^ 2 * moment a := by
  rw [block_energy]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [weights,mono_energy ha,one_pow,one_mul]

theorem block_bound_unit (c : (ι → ℕ) → ℂ) (k : ℕ) (v : W ι) :
    ‖block c k v‖ ^ 2 ≤ energy 1 (block c k) *
      ((indices ι k).card * (‖v‖^2)^k / (area ι).real univ) := by
  rw [block_at_one,← norm_monomials_sum,Finset.mul_sum,Finset.sum_div]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ ↦ mul_nonneg (sq_nonneg _)
    (moment_pos a).le) (fun _ _ ↦ div_nonneg (by positivity) (area_pos _).le) ?_
  intro a ha
  rw [norm_mul,mul_pow,← mul_div_assoc,le_div_iff₀ (area_pos _),← moment_card ha]
  exact le_of_eq (by ring)

theorem block_bound (c : (ι → ℕ) → ℂ) {r : ℝ} (hr : 0 < r) (k : ℕ) (v : W ι) :
    ‖block c k v‖ ^ 2 ≤ energy r (block c k) *
      ((indices ι k).card * (‖v‖^2 / r^2)^k / sphereArea ι r) := by
  apply (block_bound_unit c k v).trans
  rw [block_scale c k r,sphereArea,div_pow]
  have := area_pos ι
  exact le_of_eq (by field_simp)

theorem sum_dimensions (ι : Type) [Fintype ι] [Nonempty ι] {q : ℝ}
    (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun k ↦ ((indices ι k).card : ℝ) * q ^ k)
      (1 / (1-q)^Fintype.card ι) := by
  have hm := Fintype.card_pos (α := ι)
  have e (k : ℕ) :
      (indices ι k).card = (k + (Fintype.card ι - 1)).choose (Fintype.card ι - 1) := by
    rw [card_indices,show Fintype.card ι + k - 1 = k + (Fintype.card ι - 1) by omega,
      Nat.choose_symm_add]
  simp_rw [e]
  simpa only [Nat.sub_add_cancel hm] using
    hasSum_choose_mul_geometric_of_norm_lt_one (Fintype.card ι - 1)
      (show ‖q‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg h0])

end ANNS.ChapterIII.Hardy
