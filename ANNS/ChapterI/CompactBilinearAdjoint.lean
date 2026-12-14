module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Haar integration by parts with compact support in one bilinear factor

All integrability hypotheses are proved from smoothness and compact support.
The statement includes zero-dimensional real spaces and arbitrary Haar measure.
-/

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.CompactBilinearAdjoint

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (B : F →L[ℝ] G →L[ℝ] H)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable {f : E → F} {g : E → G}
    (hf : Continuous f) (hg : Continuous g) (hK : HasCompactSupport g) :
    Integrable (fun x ↦ B (f x) (g x)) μ := by
  apply ((B.continuous.comp hf).clm_apply hg).integrable_of_hasCompactSupport
  apply hK.mono
  intro x hx hxg
  exact hx (by change B (f x) (g x)=0; rw [hxg,map_zero])

theorem directional_adjoint {f : E → F} {g : E → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g) (v : E) :
    (∫ x,B (fderiv ℝ f x v) (g x) ∂μ)=
      ∫ x,B (f x) (-fderiv ℝ g x v) ∂μ := by
  have hdf : Continuous (fun x ↦ fderiv ℝ f x v) :=
    (hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hdg : Continuous (fun x ↦ fderiv ℝ g x v) :=
    (hg.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hKg : HasCompactSupport (fun x ↦ fderiv ℝ g x v) :=
    (hK.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] G ↦ L v) rfl
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (integrable μ B hdf hg.continuous hK)
    (integrable μ B hf.continuous hdg hKg)
    (integrable μ B hf.continuous hg.continuous hK)
    (fun x _ ↦ hf.differentiable (by simp) x)
    (fun x _ ↦ hg.differentiable (by simp) x)
  have h' : (∫ x,B (fderiv ℝ f x v) (g x) ∂μ)=
      -(∫ x,B (f x) (fderiv ℝ g x v) ∂μ) := by
    simpa only [neg_neg] using (congrArg Neg.neg h).symm
  rw [h',← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ (map_neg (B (f x)) _).symm)

end ANNS.CompactBilinearAdjoint
