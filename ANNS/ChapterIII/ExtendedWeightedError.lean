module

public import ANNS.ChapterIII.ExtendedGradientSum

/-! # ANNS III.2.107, generalizing I.8.63 (RiemannianWeightedError). Bound each differentiated product relative to the common nonsmooth value
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type*} [EMetricSpace M] [ChartedSpace G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "I" => 𝓘(ℝ,G)
local notation "F" => TangentSpace I

variable {w v f : M → ℝ} {L d : ℝ}

private theorem combine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : V}
    {r s : ℝ} (hr : 0 ≤ r) (hs : |s| ≤ d) (ha : ‖a‖ ≤ 4*L) :
    ‖r • a + s • b‖ ≤ r * (4*L) + d * ‖b‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hr) (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

theorem weighted_error (hw : ContMDiff I 𝓘(ℝ) ∞ w) (h₀ : ∀ y,0 ≤ w y)
    (hv : ∀ y ∈ tsupport w,ContMDiffAt I 𝓘(ℝ) ∞ v y ∧ |v y - f y| ≤ d ∧
      ‖grad (G := G) v y‖ ≤ 4 * L) (y : M) :
    ContMDiffAt I 𝓘(ℝ) ∞ (w*v) y ∧ |(w*v) y - w y * f y| ≤ w y * d ∧
      ‖grad (G := G) (w*v) y - f y • grad (G := G) w y‖ ≤
        w y * (4*L) + d * ‖grad (G := G) w y‖ := by
  by_cases hy : y ∈ tsupport w
  · obtain ⟨hs,ha,hg⟩ := hv y hy
    refine ⟨(hw y).smul hs,?_,?_⟩
    · rw [Pi.mul_apply,← mul_sub,abs_mul,abs_of_nonneg (h₀ y)]
      exact mul_le_mul_of_nonneg_left ha (h₀ y)
    · rw [grad_mul (hw y) hs,add_sub_assoc,← sub_smul (v y) (f y) (grad (G := G) w y)]
      exact combine (a := grad (G := G) v y) (b := grad (G := G) w y) (h₀ y) ha hg
  · have he : w =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    have he' : w*v =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [he] with z hz
      simp [hz]
    refine ⟨contMDiffAt_const.congr_of_eventuallyEq he',?_,?_⟩
    · simp [he'.eq_of_nhds,he.eq_of_nhds]
    · rw [grad_congr he,grad_congr he',grad_const,he.eq_of_nhds]
      simp [ContinuousLinearMap.opNorm_zero]

end ANNS.ChapterIII.ExtendedCutoff
