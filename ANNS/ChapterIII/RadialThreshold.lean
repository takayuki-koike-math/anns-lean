module

public import ANNS.ChapterIII.HardyLowerBound
public import ANNS.ChapterIII.TaylorOrder

/-! # ANNS III.2.63. The integer threshold and necessity of the indicated maximal ideal power -/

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

open Oka.HolGerm Oka.Grauert.Cut VanishingOrder

def threshold (a : ℝ) (n : ℕ) := ⌊a⌋₊ + 1 - n

theorem threshold_le (ha : 0 ≤ a) : threshold a n ≤ k ↔ a < (k : ℝ) + n := by
  rw [← Nat.cast_add,← Nat.floor_lt ha]
  unfold threshold
  omega

theorem threshold_max (ha : 0 ≤ a) (n : ℕ) :
    (threshold a n : ℤ) = max 0 (⌊a⌋ - n + 1 : ℤ) := by
  rw [← Int.natCast_floor_eq_floor ha]
  unfold threshold
  omega

variable [Nonempty ι]

theorem necessary_ideal (hr : 0 < r) (ha : 0 ≤ a)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (hi : IntegrableOn (radialWeight a f) (ball 0 r)) :
    ofFun f (hf 0 (mem_closedBall_self hr.le)) ∈ maximal (W ι) ^ threshold a (Fintype.card ι) := by
  obtain ⟨P,hP⟩ := hf 0 (mem_closedBall_self hr.le)
  rw [mem_iff_coefficients hP]
  intro α hα
  by_contra hn
  exact not_le.mpr hα ((threshold_le ha).mpr (radial_necessary hr hf hP hi hn))

theorem radial_power (ha : 0 ≤ a) (h : threshold a (Fintype.card ι) ≤ k) (hr : 0 < r) :
    IntegrableOn (fun v : W ι ↦ ‖v‖ ^ ((k : ℝ)*2 + (-2*a))) (ball 0 r) := by
  rw [rpow_ball volume hr,real_dim]
  push_cast
  linarith [(threshold_le ha).mp h]

end ANNS.ChapterIII.WeightedIntegral
