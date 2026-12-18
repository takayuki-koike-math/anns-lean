module

public import ANNS.ChapterIII.PolydiscPowers
public import ANNS.ChapterIII.WeightComparison

/-! # ANNS III.2.63. The product logarithmic weight and elementary power estimates -/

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

variable {z : ι → ℂ} {γ : ι → ℝ} {φ : (ι → ℂ) → EReal} {u : (ι → ℂ) → ℂ}

def prodLog (γ : ι → ℝ) (z : ι → ℂ) := ∑ j, γ j * Real.log (‖z j‖ ^ 2)

def prodPower (γ : ι → ℝ) (z : ι → ℂ) := ∏ j, ‖z j‖ ^ (-2 * γ j)

def prodWeight (γ : ι → ℝ) (u : (ι → ℂ) → ℂ) (z : ι → ℂ) := ‖u z‖ ^ 2 * prodPower γ z

def power (k : ℕ) (a : ℝ) := (k : ℝ) * 2 + (-2*a)

theorem power_iff (ha : 0 ≤ a) : -2 < power k a ↔ ⌊a⌋₊ ≤ k := by
  rw [← Nat.lt_succ_iff, Nat.floor_lt ha,Nat.cast_succ]
  unfold power
  constructor <;> intro h <;> linarith

theorem mul_power {x : ℂ} (hx : x ≠ 0) (k : ℕ) (a : ℝ) :
    ‖x ^ k‖ ^ 2 * ‖x‖ ^ (-2*a) = ‖x‖ ^ power k a := by
  rw [power,Real.rpow_add (norm_pos_iff.mpr hx),Real.rpow_natCast_mul (norm_nonneg _),
    Real.rpow_two,norm_pow]

theorem prodPower_nonneg (γ : ι → ℝ) (z : ι → ℂ) : 0 ≤ prodPower γ z :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

theorem prodPower_measurable (γ : ι → ℝ) : Measurable (prodPower γ) :=
  Finset.measurable_prod _ (fun i _ ↦ (measurable_pi_apply i).norm.pow_const _)

theorem exp_prodLog (γ : ι → ℝ) (hz : offPlanes z) :
    prodPower γ z = Real.exp (-prodLog γ z) := by
  rw [prodLog,← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr (hz i)),Real.log_pow]
  congr 1
  push_cast
  ring

theorem product_compare (hu : AnalyticAt ℂ u 0) (hb : BoundedOff φ (prodLog γ) offPlanes) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in ball 0 r, density u φ v) < ⊤ ↔
      IntegrableOn (prodWeight γ u) (ball 0 r) :=
  compare_small hb ae_offPlanes (fun _ hv ↦ exp_prodLog γ hv) (prodPower_measurable γ)
    (hu.eventually_analyticAt.mono fun _ hv ↦ hv.continuousAt)

end ANNS.ChapterIII.WeightedIntegral
