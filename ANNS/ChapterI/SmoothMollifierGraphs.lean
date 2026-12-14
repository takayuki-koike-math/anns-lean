module

public import ANNS.ChapterI.PointwiseMollifiers
public import ANNS.ChapterI.WeakWirtinger

/-! # Smooth convolution approximation in actual weak derivative graphs

The input is an arbitrary compactly supported L2 function. For a given weak
derivative, its mollified L2 value is identified with the classical derivative
of the smooth convolution, using uniqueness of the actual distribution graph.
The weak derivative itself need not be assumed compactly supported.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ContDiff SchwartzMap

namespace ANNS.PointwiseMollifiers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

def schwartz {θ : E → ℝ} (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f) : 𝓢(E,ℂ) :=
  (point_compact μ hs hk).toSchwartzMap (point_smooth μ hc hs hf)

theorem schwartz_apply {θ : E → ℝ} (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f) (x : E) :
    schwartz μ hc hs hf hk x=∫ y,θ y • f (x-y) ∂μ := rfl

theorem mollify_eq_schwartz {θ : E → ℝ} (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f) :
    EuclideanMollifiers.mollify μ θ (hf.toLp f)=(schwartz μ hc hs hf hk).toLp 2 μ :=
  mollify_eq_point μ hc.continuous hs hf hk

theorem smooth_weak_derivative {θ : E → ℝ} (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (hn : ∀ y,0 ≤ θ y) (hm : ∫ y,θ y ∂μ=1)
    {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f)
    (w : List E) (g : Lp ℂ 2 μ) (hg : (hf.toLp f,g) ∈ (WeakJets.weakDerivative μ w).graph) :
    (WeakJets.schwartzWord w (schwartz μ hc hs hf hk)).toLp 2 μ=
      EuclideanMollifiers.mollify μ θ g := by
  have h := EuclideanMollifiers.mollify_weakDerivative μ θ hc.continuous hs hn hm w hg
  rw [mollify_eq_schwartz μ hc hs hf hk] at h
  exact (WeakJets.weakDerivative μ w).mem_graph_snd_inj
    (WeakJets.weakDerivative_schwartz_graph μ w _) h rfl

theorem smooth_graph_tendsto {ι : Type*} (θ : ι → E → ℝ)
    (hc : ∀ i,ContDiff ℝ ∞ (θ i)) (hs : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i y,0 ≤ θ i y) (hm : ∀ i,∫ y,θ i y ∂μ=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hradius : ∀ i y,θ i y ≠ 0 → ‖y‖ ≤ r i)
    {f : E → ℂ} (hf : MemLp f 2 μ) (hk : HasCompactSupport f)
    (w : List E) (g : Lp ℂ 2 μ) (hg : (hf.toLp f,g) ∈ (WeakJets.weakDerivative μ w).graph) :
    Tendsto (fun i ↦ ((schwartz μ (hc i) (hs i) hf hk).toLp 2 μ,
      (WeakJets.schwartzWord w (schwartz μ (hc i) (hs i) hf hk)).toLp 2 μ)) l (𝓝 (hf.toLp f,g)) := by
  simp_rw [smooth_weak_derivative μ _ _ (hn _) (hm _) hf hk w g hg,
    ← mollify_eq_schwartz μ]
  exact (EuclideanMollifiers.mollify_tendsto μ θ (fun i ↦ (hc i).continuous) hs hn hm l r hr hradius _).prodMk_nhds
    (EuclideanMollifiers.mollify_tendsto μ θ (fun i ↦ (hc i).continuous) hs hn hm l r hr hradius _)

end ANNS.PointwiseMollifiers
