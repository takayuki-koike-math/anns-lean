module

public import ANNS.ChapterI.EuclideanMollifiers
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Actual smooth convolution agrees with the L2 Bochner mollifier

For compactly supported L2 data, no smoothness of the input is assumed.
The pointwise convolution is smooth and compactly supported. Fubini and
Schwartz testing identify its L2 class with the previously constructed
Bochner average. This is the local cutoff step used in Appendix I.8.38.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ContDiff SchwartzMap Convolution

namespace ANNS.PointwiseMollifiers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

def point (θ : E → ℝ) (f : E → ℂ) : E → ℂ :=
  θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,μ] f

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem point_apply (θ : E → ℝ) (f : E → ℂ) (x : E) :
    point μ θ f x=∫ y,θ y • f (x-y) ∂μ := rfl

theorem point_smooth {θ : E → ℝ} (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    {f : E → ℂ} (hf : MemLp f 2 μ) : ContDiff ℝ ∞ (point μ θ f) :=
  hs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hc
    (hf.locallyIntegrable (by norm_num))

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem point_compact {θ : E → ℝ} (hs : HasCompactSupport θ)
    {f : E → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (point μ θ f) :=
  hs.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf

theorem point_memLp {θ : E → ℝ} (hc : Continuous θ) (hs : HasCompactSupport θ)
    {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f) : MemLp (point μ θ f) 2 μ :=
  (hs.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hc
    (hf.locallyIntegrable (by norm_num))).memLp_of_hasCompactSupport (point_compact μ hs hk)

omit [BorelSpace E] in
theorem compact_integrable {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f) :
    Integrable f μ :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
    ((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact hk)

def test (φ : 𝓢(E,ℂ)) : Lp ℂ 2 μ →L[ℂ] ℂ :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp (Lp.toTemperedDistributionCLM ℂ μ 2)

theorem mollify_test {θ : E → ℝ} (hc : Continuous θ) (hs : HasCompactSupport θ)
    (u : Lp ℂ 2 μ) (φ : 𝓢(E,ℂ)) :
    Lp.toTemperedDistributionCLM ℂ μ 2 (EuclideanMollifiers.mollify μ θ u) φ=
      ∫ y,θ y • (∫ x,φ x*u (x-y) ∂μ) ∂μ := by
  have hi : Integrable (fun y ↦ θ y • L2Translations.shift μ y u) μ :=
    (hc.smul (L2Translations.shift_continuous μ u)).integrable_of_hasCompactSupport hs.smul_right
  change test μ φ (∫ y,θ y • L2Translations.shift μ y u ∂μ)=_
  rw [← (test μ φ).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ContinuousLinearMap.map_smul_of_tower]
  congr 1
  change Lp.toTemperedDistributionCLM ℂ μ 2 (L2Translations.shift μ y u) φ=_
  rw [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [L2Translations.shift_ae μ y u] with x hx
  simp only [hx,smul_eq_mul,sub_eq_add_neg,add_comm]

theorem point_test {θ : E → ℝ} (hθ : Integrable θ μ)
    {f : E → ℂ} (hf : Integrable f μ) (φ : 𝓢(E,ℂ)) :
    (∫ x,φ x*point μ θ f x ∂μ)=∫ y,θ y • (∫ x,φ x*f (x-y) ∂μ) ∂μ := by
  have hj : Integrable (fun p : E × E ↦ φ p.1*(θ p.2 • f (p.1-p.2))) (μ.prod μ) :=
    (hθ.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf).bdd_mul
      (φ.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall (fun p ↦ SchwartzMap.norm_le_seminorm ℝ φ p.1))
  calc
    _ = ∫ x,∫ y,φ x*(θ y • f (x-y)) ∂μ ∂μ := by
      simp only [point_apply,integral_const_mul]
    _ = ∫ y,∫ x,φ x*(θ y • f (x-y)) ∂μ ∂μ := integral_integral_swap hj
    _ = _ := by
      congr 1
      funext y
      rw [← integral_smul]
      congr 1
      funext x
      simp only [mul_smul_comm]

theorem mollify_eq_point {θ : E → ℝ} (hc : Continuous θ) (hs : HasCompactSupport θ)
    {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f) :
    EuclideanMollifiers.mollify μ θ (hf.toLp f)=
      (point_memLp μ hc hs hf hk).toLp (point μ θ f) := by
  apply WeakJets.lp_distribution_injective μ
  ext φ
  rw [mollify_test μ hc hs]
  rw [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_apply]
  rw [integral_congr_ae (EventuallyEq.smul (EventuallyEq.rfl)
    (point_memLp μ hc hs hf hk).coeFn_toLp)]
  simp only [smul_eq_mul]
  rw [point_test μ (hc.integrable_of_hasCompactSupport hs) (compact_integrable μ hf hk)]
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp.comp_tendsto (measurePreserving_sub_right μ y).quasiMeasurePreserving.tendsto_ae] with x hx
  simp only [Function.comp_apply] at hx
  rw [hx]

end ANNS.PointwiseMollifiers
