module

public import ANNS.ChapterIII.PolarIntegrability

/-! # ANNS III.2.63. Each nonzero Taylor coefficient forces its full radial power to be integrable -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

variable {P : FormalMultilinearSeries ℂ (W ι) ℂ}

theorem monomial_le_energy (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) (α : ι → ℕ) :
    ‖coefficients P α‖ ^ 2 * energy r (mono α) ≤ energy r f := by
  let k := ∑ i, α i
  have h := (formula_117 hr hf hP {k}).1
  rw [truncation_energy,Finset.sum_singleton,block_energy] at h
  exact le_trans (Finset.single_le_sum (f := weights (coefficients P) r)
    (fun i _ ↦ mul_nonneg (sq_nonneg _) (energy_nonneg hr _)) (mem_indices.mpr rfl)) h

variable [Nonempty ι]

theorem radial_necessary (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) (h : IntegrableOn (radialWeight a f) (ball 0 r))
    {α : ι → ℕ} (hc : coefficients P α ≠ 0) :
    a < (∑ i, α i : ℕ) + (Fintype.card ι : ℝ) := by
  let k := ∑ i, α i
  let n := Fintype.card ι
  let C := ‖coefficients P α‖ ^ 2 * moment α
  have hc' : 0 < C := mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (moment_pos α)
  let d := 2*k + 2*n - 1
  let p : ℝ := d + (-2*a)
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioo 0 r) := by
    refine ((polar_test h).const_mul C⁻¹).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hb := monomial_le_energy ht.1.le (hf.mono (closedBall_subset_closedBall ht.2.le)) hP α
    rw [mono_energy (mem_indices.mpr (show ∑ i, α i = k from rfl))] at hb
    have hC : C * t ^ d ≤ energy t f := by
      dsimp only [C,d,n]
      rwa [mul_assoc,mul_comm (moment α)]
    rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ht.1 _),← div_eq_inv_mul,
      le_div_iff₀ hc',mul_comm]
    dsimp only [p]
    rw [Real.rpow_add ht.1,Real.rpow_natCast,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.1.le _)
  have hb := (ANNS.ChapterI.lemma_4_2 hr).mp hi
  have hp : 1 ≤ 2*k + 2*n := by have hn : 0 < n := Fintype.card_pos;omega
  dsimp only [p,d] at hb
  rw [Nat.cast_sub hp] at hb
  push_cast at hb
  change a < (k : ℝ) + n
  linarith

end ANNS.ChapterIII.WeightedIntegral
