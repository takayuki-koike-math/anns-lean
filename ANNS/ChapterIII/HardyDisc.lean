module

public import ANNS.ChapterIII.HardyMultiplication

/-! # ANNS III.1.24. The disc and the one-dimensional coefficient formula -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
variable {r ρ : ℝ} {f : W Unit → ℂ} {P : FormalMultilinearSeries ℂ (W Unit) ℂ}

abbrev line := (OrthonormalBasis.singleton Unit ℂ).repr

@[simp] theorem line_apply (z : ℂ) (i : Unit) : line z i = z := by
  simp [line]

theorem line_symm_apply (w : W Unit) : line.symm w = w () := by
  exact (line_apply (line.symm w) ()).symm.trans
    (congrArg (fun u : W Unit ↦ u ()) (line.apply_symm_apply w))

theorem indices_singleton (k : ℕ) : indices Unit k = {fun _ ↦ k} := by
  ext a
  rw [mem_indices,Fintype.sum_unique,Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ by cases i;exact h,fun h ↦ by rw [h]⟩

theorem block_one (c : (Unit → ℕ) → ℂ) (k : ℕ) (w : W Unit) :
    block c k w = c (fun _ ↦ k) * (line.symm w)^k := by
  rw [block,indices_singleton,Finset.sum_singleton,mono,Fintype.prod_unique,line_symm_apply]

theorem energy_one (c : (Unit → ℕ) → ℂ) (k : ℕ) (r : ℝ) :
    energy r (block c k) =
      2 * Real.pi * r * (‖c (fun _ ↦ k)‖ ^ 2 * r^(2*k)) := by
  rw [formula_116,indices_singleton,Finset.sum_singleton,Fintype.prod_unique,
    Fintype.card_unique,pow_one,show 2*k + 2*1 - 1 = 2*k+1 by omega,pow_succ,
    show k + 1 - 1 = k by omega]
  have h : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem hasSum_one (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) :
    HasSum (fun k ↦ 2 * Real.pi * r * (‖coefficients P (fun _ ↦ k)‖ ^ 2 * r^(2*k)))
      (energy r f) := by
  simpa only [energy_one] using formula_114 hr hf hP

theorem energy_series_one (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hP : HasFPowerSeriesAt f P 0) :
    energy r f = 2 * Real.pi * r *
      ∑' k : ℕ, ‖coefficients P (fun _ ↦ k)‖ ^ 2 * r^(2*k) := by
  rw [← tsum_mul_left]
  exact (hasSum_one hr.le hf hP).tsum_eq.symm

end ANNS.ChapterIII.Hardy
