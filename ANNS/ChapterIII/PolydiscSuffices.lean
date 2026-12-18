module

public import ANNS.ChapterIII.SimultaneousDivision
public import ANNS.ChapterIII.ProductWeight

/-! # ANNS III.2.63. Sufficiency by coordinate factorization and separation into one-dimensional radial integrals -/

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

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder

theorem prodWeight_eq {h : ℂ} {α : ι → ℕ} (hz : offPlanes z)
    (he : u z = (∏ j, z j ^ α j) * h) (γ : ι → ℝ) :
    prodWeight γ u z = ‖h‖^2 * ∏ j, ‖z j‖ ^ power (α j) (γ j) := by
  rw [prodWeight,he,norm_mul,mul_comm _ ‖h‖,mul_pow,mul_assoc,norm_prod,prodPower,← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ mul_power (hz j) _ _)

theorem sufficient_product (hγ : ∀ i, 0 ≤ γ i) (hu : AnalyticAt ℂ u 0) (ho : Orders γ u hu) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn (prodWeight γ u) (ball 0 r) := by
  obtain ⟨g,hg,hg'⟩ := remove_all hu ho
  let C := ‖g 0‖ + 1
  let a (j : ι) := power ⌊γ j⌋₊ (γ j)
  have hb : ∀ᶠ y in 𝓝 (0 : ι → ℂ), ‖g y‖ < C :=
    hg.continuousAt.tendsto.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨s,hs,hS⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hg'.and hb).and hu.eventually_analyticAt)
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  have hB := ball_subset_ball (x := (0 : ι → ℂ)) hr.2.le
  have hc : ContinuousOn u (ball 0 r) := fun v hv ↦
    (hS v (hB hv)).2.continuousAt.continuousWithinAt
  have hi := integrable_product (γ := a) hr.1 fun i ↦ (power_iff (hγ i)).mpr le_rfl
  refine (hi.const_mul (C^2)).mono'
    (((hc.norm.pow 2).aestronglyMeasurable measurableSet_ball).mul
      (prodPower_measurable γ).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_of_ae ae_offPlanes,ae_restrict_mem measurableSet_ball] with v hv hv'
  obtain ⟨he,hc⟩ := (hS v (hB hv')).1
  have hp : 0 ≤ ∏ j, ‖v j‖ ^ a j := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_eq_abs,prodWeight_eq (α := fun j ↦ ⌊γ j⌋₊) hv he,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc.le _) hp

end ANNS.ChapterIII.WeightedIntegral
