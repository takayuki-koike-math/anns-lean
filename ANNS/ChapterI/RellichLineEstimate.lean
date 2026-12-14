module

public import ANNS.ChapterI.L2Translations
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A unit-segment estimate for translates in Euclidean space

The signed direction is chosen to agree with the actual Haar translation
used by our L² mollifiers. No Hilbert structure on the model is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.CompactSobolev

abbrev segmentMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

local instance probSegment : IsProbabilityMeasure segmentMeasure :=
  ⟨by simp [segmentMeasure,Real.volume_Ioc]⟩

theorem segment_sq (g : ℝ → ℂ) (hg : Continuous g) :
    ‖∫ t,g t ∂segmentMeasure‖^2 ≤ ∫ t,‖g t‖^2 ∂segmentMeasure := by
  have h1 : Integrable (fun t ↦ ‖g t‖) segmentMeasure :=
    hg.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : Integrable (fun t ↦ ‖g t‖^2) segmentMeasure :=
    (hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2) ?_
  exact (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
    (Eventually.of_forall fun _ ↦ norm_nonneg _) h1 h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem translate_sq {f : E → ℂ} (hf : ContDiff ℝ 1 f) (v x : E) :
    ‖f (-v+x)-f x‖^2 ≤ ∫ t,‖fderiv ℝ f (t • (-v)+x) (-v)‖^2 ∂segmentMeasure := by
  let g : ℝ → ℂ := fun t ↦ fderiv ℝ f (t • (-v)+x) (-v)
  have hg : Continuous g :=
    ((hf.continuous_fderiv (by simp)).comp (show Continuous (fun t : ℝ ↦ t • (-v)+x)
      by fun_prop)).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ f (s • (-v)+x)) (g t) t := by
    have h := (hf.differentiable (by simp) (t • (-v)+x)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const (-v)).add_const x)
    rw [one_smul] at h
    exact h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ ↦ hd t) (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul,zero_add] at he
  have H := segment_sq g hg
  rw [show (∫ t,g t ∂segmentMeasure)=f (-v+x)-f x from he] at H
  exact H

end ANNS.CompactSobolev
