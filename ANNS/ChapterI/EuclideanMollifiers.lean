module

public import ANNS.ChapterI.WeakDerivativeTranslations
public import ANNS.ChapterI.ConcentrationKernels
public import ANNS.ChapterI.ProbabilityKernels

/-! # Euclidean L2 mollification preserves all weak derivative graphs

The formula is the actual Bochner integral of translated L2 classes. Kernel
normalization and shrinking support imply strong convergence of every given
weak derivative, with no compactness assumption on the ambient vector space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory

namespace ANNS.EuclideanMollifiers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def mollify (θ : E → ℝ) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ∫ y,θ y • L2Translations.shift μ y u ∂μ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mollify_eq_mean (θ : E → ℝ) (hc : Continuous θ)
    (hn : ∀ y,0 ≤ θ y) (u : Lp ℂ 2 μ) :
    mollify μ θ u=∫ y,L2Translations.shift μ y u ∂ProbabilityKernels.measure μ θ := by
  rw [ProbabilityKernels.integral_eq μ θ hc.measurable hn]
  rfl

theorem mollify_weakDerivative (θ : E → ℝ) (hc : Continuous θ) (hs : HasCompactSupport θ)
    (hn : ∀ y,0 ≤ θ y) (hm : ∫ y,θ y ∂μ=1) (w : List E) {u v : Lp ℂ 2 μ}
    (h : (u,v) ∈ (WeakJets.weakDerivative μ w).graph) :
    (mollify μ θ u,mollify μ θ v) ∈ (WeakJets.weakDerivative μ w).graph := by
  let : IsProbabilityMeasure (ProbabilityKernels.measure μ θ) :=
    ProbabilityKernels.probability μ θ (hc.integrable_of_hasCompactSupport hs) hn hm
  rw [mollify_eq_mean μ θ hc hn,mollify_eq_mean μ θ hc hn]
  exact WeakJets.weakDerivative_mean μ w (ProbabilityKernels.measure μ θ) h

theorem mollify_tendsto {ι : Type*} (θ : ι → E → ℝ)
    (hc : ∀ i,Continuous (θ i)) (hk : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i y,0 ≤ θ i y) (hm : ∀ i,∫ y,θ i y ∂μ=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hs : ∀ i y,θ i y ≠ 0 → ‖y‖ ≤ r i) (u : Lp ℂ 2 μ) :
    Tendsto (fun i ↦ mollify μ (θ i) u) l (𝓝 u) := by
  let ν := fun i ↦ ProbabilityKernels.measure μ (θ i)
  let : ∀ i,IsProbabilityMeasure (ν i) := fun i ↦
    ProbabilityKernels.probability μ (θ i) ((hc i).integrable_of_hasCompactSupport (hk i)) (hn i) (hm i)
  have hcon := ConcentratingAverages.concentratesAt_of_shrinking_balls ν l 0 r hr (by
    intro i
    filter_upwards [ProbabilityKernels.ae_support μ (θ i) (hc i).measurable] with y hy
    simpa only [dist_zero_right] using hs i y hy)
  have he (i : ι) : mollify μ (θ i) u=L2Translations.mean μ (ν i) u :=
    mollify_eq_mean μ (θ i) (hc i) (hn i) u
  simp_rw [he]
  exact L2Translations.mean_tendsto μ ν l hcon u

end ANNS.EuclideanMollifiers
