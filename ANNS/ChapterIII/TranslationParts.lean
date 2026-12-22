module

public import ANNS.ChapterIII.WeakTranslationBrackets

/-! # ANNS III.2.107. Moving a derivative onto the averaging kernel -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


def dk (K : E → ℝ) (v t : E) : ℝ := fderiv ℝ K t v

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem dk_continuous (hK : ContDiff ℝ 1 K) (v : E) : Continuous (dk K v) :=
  (hK.continuous_fderiv (by simp)).clm_apply continuous_const

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem dk_support (hs : HasCompactSupport K) (v : E) : HasCompactSupport (dk K v) :=
  (hs.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L v) rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem scaled_derivative (ε : ℝ) (x v t : E) (φ : 𝓢(E,ℂ)) :
    fderiv ℝ (fun y ↦ φ (x-ε • y)) t v = -(ε : ℂ) * (∂_{v} φ) (x-ε • t) := by
  have he := (φ.differentiableAt (x := x-ε • t)).hasFDerivAt.comp t
    (((hasFDerivAt_id (𝕜 := ℝ) t).const_smul ε).const_sub x)
  change fderiv ℝ ((φ : E → ℂ) ∘ (fun y ↦ x-(ε • (id : E → E)) y)) _ _ = _
  rw [he.fderiv]
  change fderiv ℝ φ (x-ε • t) (-(ε • v)) = -(ε : ℂ) * fderiv ℝ φ (x-ε • t) v
  rw [map_neg,map_smul,Complex.real_smul,neg_mul]

theorem translation_parts (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K)
    (ε : ℝ) (x v : E) (φ : 𝓢(E,ℂ)) :
    (ε : ℂ) * (∫ t,(K t : ℂ) * (∂_{v} φ) (x-ε • t) ∂μ) =
      ∫ t,(dk K v t : ℂ) * φ (x-ε • t) ∂μ := by
  let F : E → ℂ := fun t ↦ K t
  let G : E → ℂ := fun t ↦ φ (x-ε • t)
  have hf : ContDiff ℝ 1 F := Complex.ofRealCLM.contDiff.comp hK
  have hg : ContDiff ℝ 1 G :=
    (φ.smooth 1).comp (contDiff_const.sub (contDiff_const.smul contDiff_id))
  have hc : HasCompactSupport F := hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hd : HasCompactSupport (fun t ↦ fderiv ℝ F t v) :=
    (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℂ ↦ L v) rfl
  have he (t) : fderiv ℝ F t v = (dk K v t : ℂ) := by
    have ht := Complex.ofRealCLM.hasFDerivAt.comp t (hK.differentiable (by simp) t).hasFDerivAt
    exact congrArg (fun L : E →L[ℝ] ℂ ↦ L v) ht.fderiv
  have hw := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := F) (g := G) (v := v)
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous
      |>.integrable_of_hasCompactSupport hd.mul_right)
    ((hf.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hc.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun t _ ↦ hf.differentiable (by simp) t) (fun t _ ↦ hg.differentiable (by simp) t)
  simp only [he,G,scaled_derivative] at hw
  rw [← neg_inj,← integral_const_mul,← integral_neg,← hw]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  unfold F
  ring

end ANNS.ChapterIII.Friedrichs
