module

public import ANNS.ChapterIII.ProductWeight

/-! # ANNS III.2.63. Lower bounds on a small tube through a nonzero residual value -/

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

theorem prodPower_le (hγ : ∀ i, 0 ≤ γ i) (hz : offPlanes z)
    (hb : z ∈ ball 0 1) (j : ι) : ‖z j‖ ^ (-2 * γ j) ≤ prodPower γ z := by
  rw [polydisc zero_lt_one,mem_univ_pi] at hb
  have h (i : ι) : 1 ≤ ‖z i‖ ^ (-2 * γ i) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr (hz i))
      (by simpa only [mem_ball,dist_zero_right] using (show dist (z i) 0 ≤ 1 from (hb i).le))
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hγ i))
  rw [prodPower,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact le_mul_of_one_le_right (Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.one_le_prod₀ fun i _ ↦ h i)

theorem lower (hγ : ∀ i, 0 ≤ γ i) (hz : offPlanes z) (hb : z ∈ ball 0 1)
    {j : ι} {v : ℂ} (he : u z = z j ^ k * v) (hc : C ≤ ‖v‖ ^ 2) :
    C * ‖z j‖ ^ power k (γ j) ≤ prodWeight γ u z := by
  rw [← mul_power (hz j),prodWeight,he,norm_mul,mul_pow,mul_comm _ (‖v‖ ^ 2),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    (prodPower_le hγ hz hb j) (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)

theorem tube_test (hγ : ∀ i, 0 ≤ γ i) (hi : IntegrableOn (prodWeight γ u) (ball 0 r))
    {g : (ι → ℂ) → ℂ} {j : ι} (hz : z j = 0)
    (h : ∀ᶠ y in 𝓝 z, y ∈ ball 0 r ∧ y ∈ ball 0 1 ∧
      u y = y j ^ k * g y ∧ C ≤ ‖g y‖ ^ 2) (hc : 0 < C) : ⌊γ j⌋₊ ≤ k := by
  obtain ⟨s,hs,hh⟩ := Metric.eventually_nhds_iff_ball.mp h
  have hsub : ball z s ⊆ ball 0 r := fun y hy ↦ (hh y hy).1
  apply (power_iff (hγ j)).mp
  refine single_power j hz hs (((hi.mono_set hsub).const_mul C⁻¹).mono'
    ((measurable_pi_apply j).norm.pow_const _).aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_of_ae ae_offPlanes,ae_restrict_mem measurableSet_ball] with y hy hy'
  obtain ⟨_,hv,he,hb⟩ := hh y hy'
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),← div_eq_inv_mul,
    le_div_iff₀ hc,mul_comm]
  exact lower hγ hy hv he hb

end ANNS.ChapterIII.WeightedIntegral
