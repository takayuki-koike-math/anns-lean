module

public import ANNS.ChapterI.CompactPullbackLpBounds
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Bounded compactly localized coordinate pullback on actual L² classes

The coefficient is continuous on a compact subset of a coordinate overlap.
The inverse Jacobian proves the bound and well-definedness on a.e. classes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open Set Function Filter MeasureTheory
open scoped ENNReal Classical

namespace ANNS.CoordinateMeasureChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (e : OpenPartialHomeomorph E E)
    (hψ : ContDiffOn ℝ 1 e.symm e.target)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ e.source)
    (A : E → ℂ) (hA : ContinuousOn A K)

def compactKernelFunction (K : Set E) (A f : E → ℂ) : E → ℂ :=
  K.indicator (fun y ↦ A y * f (e y))

include hψ hK hKS

theorem compact_comp_memLp {f : E → ℂ} (hf : MemLp f 2 μ) :
    MemLp (f ∘ e) 2 (μ.restrict K) := by
  obtain ⟨c,hc,hbound⟩ := map_restrict_compact_le μ e hψ hK hKS
  exact ((hf.restrict (e '' K)).of_measure_le_smul hc hbound).comp_of_map
    ((e.continuousOn.mono hKS).aemeasurable hK.measurableSet)

include hA in
theorem compactKernel_memLp {f : E → ℂ} (hf : MemLp f 2 μ) :
    MemLp (compactKernelFunction e K A f) 2 μ := by
  apply (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
  have hc := compact_comp_memLp μ e hψ hK hKS hf
  obtain ⟨c,hcA⟩ := hK.exists_bound_of_continuousOn hA
  apply hc.of_le_mul (c := c) ((hA.aestronglyMeasurable_of_isCompact hK hK.measurableSet).mul hc.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  change ‖A y*f (e y)‖ ≤ c*‖f (e y)‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hcA y hy) (norm_nonneg _)

theorem compactKernel_congr {f g : E → ℂ} (h : f =ᵐ[μ] g) :
    compactKernelFunction e K A f =ᵐ[μ] compactKernelFunction e K A g := by
  have hp := (quasiMeasurePreserving μ e (hψ.differentiableOn one_ne_zero)).ae (ae_restrict_of_ae h)
  have hKp : (f ∘ e) =ᵐ[μ.restrict K] (g ∘ e) :=
    ae_restrict_of_ae_restrict_of_subset hKS hp
  have H := (ae_restrict_iff' hK.measurableSet).mp hKp
  filter_upwards [H] with y hy
  by_cases hyK : y ∈ K
  · simp only [compactKernelFunction,indicator_of_mem hyK,show f (e y)=g (e y) from hy hyK]
  · simp only [compactKernelFunction,indicator_of_notMem hyK]

include hA in
theorem compactKernel_eLpNorm_bound :
    ∃ c : ℝ≥0∞,c ≠ ∞ ∧ ∀ (f : E → ℂ),MemLp f 2 μ →
      eLpNorm (compactKernelFunction e K A f) 2 μ ≤ c * eLpNorm f 2 μ := by
  obtain ⟨J,hJ,hcomp⟩ := compact_comp_eLpNorm_bound (F := ℂ) μ e hψ hK hKS
  obtain ⟨c,hcA⟩ := hK.exists_bound_of_continuousOn hA
  refine ⟨ENNReal.ofReal c * J,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ,?_⟩
  intro f hf
  rw [compactKernelFunction,eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
  have hm := compact_comp_memLp μ e hψ hK hKS hf
  have hb : ∀ᵐ y ∂μ.restrict K,‖A y*f (e y)‖ ≤ c*‖(f ∘ e) y‖ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcA y hy) (norm_nonneg _)
  calc
    _ ≤ ENNReal.ofReal c * eLpNorm (f ∘ e) 2 (μ.restrict K) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hA.aestronglyMeasurable_of_isCompact hK hK.measurableSet).mul hm.aestronglyMeasurable) hb 2
    _ ≤ ENNReal.ofReal c * (J * eLpNorm f 2 μ) :=
      mul_le_mul_of_nonneg_left (hcomp f hf) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

def compactKernelLp (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (compactKernel_memLp μ e hψ hK hKS A hA (Lp.memLp f)).toLp (compactKernelFunction e K A f)

theorem compactKernelLp_ae (f : Lp ℂ 2 μ) :
    compactKernelLp μ e hψ hK hKS A hA f =ᵐ[μ] compactKernelFunction e K A f :=
  MemLp.coeFn_toLp (compactKernel_memLp μ e hψ hK hKS A hA (Lp.memLp f))

def compactKernelLM : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := compactKernelLp μ e hψ hK hKS A hA
  map_add' f g := by
    apply Lp.ext
    filter_upwards [compactKernelLp_ae μ e hψ hK hKS A hA (f+g),
      compactKernel_congr μ e hψ hK hKS A (Lp.coeFn_add f g),
      compactKernelLp_ae μ e hψ hK hKS A hA f,compactKernelLp_ae μ e hψ hK hKS A hA g,
      Lp.coeFn_add (compactKernelLp μ e hψ hK hKS A hA f) (compactKernelLp μ e hψ hK hKS A hA g)]
      with y hfg hadd hf hg hs
    rw [hfg,hadd,hs,Pi.add_apply,hf,hg]
    by_cases hy : y ∈ K
    · simp only [compactKernelFunction,indicator_of_mem hy,Pi.add_apply,mul_add]
    · simp only [compactKernelFunction,indicator_of_notMem hy,add_zero]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [compactKernelLp_ae μ e hψ hK hKS A hA (c • f),
      compactKernel_congr μ e hψ hK hKS A (Lp.coeFn_smul c f),
      compactKernelLp_ae μ e hψ hK hKS A hA f,
      Lp.coeFn_smul c (compactKernelLp μ e hψ hK hKS A hA f)] with y hcf hsmul hf hs
    rw [hcf,hsmul,hs,Pi.smul_apply,hf]
    by_cases hy : y ∈ K
    · simp only [compactKernelFunction,indicator_of_mem hy,Pi.smul_apply,smul_eq_mul]
      ring
    · simp only [compactKernelFunction,indicator_of_notMem hy,smul_zero]

theorem compactKernelLM_bound : ∃ c : ℝ,0 ≤ c ∧ ∀ f : Lp ℂ 2 μ,
    ‖compactKernelLM μ e hψ hK hKS A hA f‖ ≤ c * ‖f‖ := by
  obtain ⟨c,hc,hbound⟩ := compactKernel_eLpNorm_bound μ e hψ hK hKS A hA
  refine ⟨c.toReal,ENNReal.toReal_nonneg,?_⟩
  intro f
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (Lp.memLp f).eLpNorm_ne_top) (hbound f (Lp.memLp f))
  rw [ENNReal.toReal_mul] at H
  change ‖(compactKernel_memLp μ e hψ hK hKS A hA (Lp.memLp f)).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  simpa only [Lp.norm_def] using H

def compactKernelCLM : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (compactKernelLM μ e hψ hK hKS A hA).mkContinuous
    (compactKernelLM_bound μ e hψ hK hKS A hA).choose
    (compactKernelLM_bound μ e hψ hK hKS A hA).choose_spec.2

theorem compactKernelCLM_ae (f : Lp ℂ 2 μ) :
    compactKernelCLM μ e hψ hK hKS A hA f =ᵐ[μ] compactKernelFunction e K A f :=
  compactKernelLp_ae μ e hψ hK hKS A hA f

end ANNS.CoordinateMeasureChange
