module

public import ANNS.ChapterI.RellichLineEstimate
public import ANNS.ChapterI.CompactSmoothL2Jets

/-! # Directional weak-norm control of translations on a smooth core

Haar invariance gives the exact L² bound of the integrated directional
derivative. Jensen and Fubini introduce no dimension-dependent constant.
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

local instance segmentProb : IsProbabilityMeasure segmentMeasure := probSegment

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem square_integral {g : E → ℂ} (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ‖g x‖^2) μ := by
  apply MemLp.integrable_norm_pow _ (by norm_num)
  norm_num
  exact hg

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem norm_square (u : Lp ℂ 2 μ) {f : E → ℂ} (hu : u =ᵐ[μ] f) :
    ‖u‖^2=∫ x,‖f x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem line_square_integrable {g : E → ℂ} (hc : Continuous g) (hg : MemLp g 2 μ) (v : E) :
    Integrable (uncurry (fun t : ℝ ↦ fun x ↦ ‖g (t • v+x)‖^2)) (segmentMeasure.prod μ) := by
  have h : Continuous (uncurry (fun t : ℝ ↦ fun x ↦ ‖g (t • v+x)‖^2)) := by
    unfold uncurry
    fun_prop
  rw [integrable_prod_iff h.aestronglyMeasurable]
  constructor
  · exact Eventually.of_forall fun t ↦ (measurePreserving_add_left μ (t • v)).integrable_comp_of_integrable
      (square_integral μ hg)
  · have he (t : ℝ) : (∫ x,‖‖g (t • v+x)‖^2‖ ∂μ)=∫ x,‖g x‖^2 ∂μ := by
      simp only [norm_pow,norm_norm]
      exact integral_add_left_eq_self (fun x ↦ ‖g x‖^2) (t • v)
    simp only [uncurry_apply_pair,he]
    exact integrable_const _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shift_ae_value (v : E) (u : Lp ℂ 2 μ) {f : E → ℂ} (hu : u =ᵐ[μ] f) :
    (L2Translations.shift μ v u - u : Lp ℂ 2 μ) =ᵐ[μ] fun x ↦ f (-v+x)-f x := by
  filter_upwards [Lp.coeFn_sub (L2Translations.shift μ v u) u,L2Translations.shift_ae μ v u,
    (measurePreserving_add_left μ (-v)).quasiMeasurePreserving.ae_eq_comp hu,hu] with x hx hs ha hb
  exact hx.trans (congrArg₂ (· - ·) (hs.trans ha) hb)

theorem shift_estimate (u w : Lp ℂ 2 μ) {f : E → ℂ} (hu : u =ᵐ[μ] f)
    (hf : ContDiff ℝ 1 f) (v : E) (hw : w =ᵐ[μ] fun x ↦ fderiv ℝ f x (-v)) :
    ‖L2Translations.shift μ v u-u‖ ≤ ‖w‖ := by
  let g := fun x ↦ fderiv ℝ f x (-v)
  have hc : Continuous g := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have H := line_square_integrable μ hc ((Lp.memLp w).ae_eq hw) (-v)
  have ha := shift_ae_value μ v u hu
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_square μ _ ha,norm_square μ w hw]
  calc
    _ ≤ ∫ x,∫ t,‖g (t • (-v)+x)‖^2 ∂segmentMeasure ∂μ :=
      integral_mono (square_integral μ ((Lp.memLp _).ae_eq ha)) H.integral_prod_right
        (fun x ↦ translate_sq hf v x)
    _ = ∫ t,∫ x,‖g (t • (-v)+x)‖^2 ∂μ ∂segmentMeasure := (integral_integral_swap H).symm
    _ = _ := by
      have he (t : ℝ) : (∫ x,‖g (t • (-v)+x)‖^2 ∂μ)=∫ x,‖g x‖^2 ∂μ :=
        integral_add_left_eq_self (fun x ↦ ‖g x‖^2) _
      simp_rw [he]
      rw [integral_const,probReal_univ,one_smul]

end ANNS.CompactSobolev
