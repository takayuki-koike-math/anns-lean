module

public import ANNS.ChapterI.SmoothMollifierGraphs
public import ANNS.ChapterI.WirtingerSobolev

/-! # I.8.38: actual multidimensional smooth d-bar approximation

For compactly supported L2 data on complex Euclidean space, the smooth
convolutions and all their classical Wirtinger derivatives converge in L2
to the given function and its distributional d-bar derivatives. Only the
combined d-bar derivatives are assumed in L2, with no real H1 premise.
Periodization to the compact quotient is a separate remaining interface.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ContDiff SchwartzMap

namespace ANNS.WirtingerMollifiers
open WeakWirtinger PointwiseMollifiers

def derivative {n : ℕ} (j : Fin n) (f : 𝓢(Space n,ℂ)) : 𝓢(Space n,ℂ) :=
  ConstantWeak.schwartzOperator coefficients (words j) f

theorem derivative_apply {n : ℕ} (j : Fin n) (f : 𝓢(Space n,ℂ)) (x : Space n) :
    derivative j f x=(1/2 : ℂ)*(fderiv ℝ f x (realDirection j)+
      Complex.I*fderiv ℝ f x (imagDirection j)) := schwartz_formula j f x

theorem smooth_dbar {n : ℕ} {θ : Space n → ℝ} (hc : ContDiff ℝ ∞ θ)
    (hs : HasCompactSupport θ) (hn : ∀ y,0 ≤ θ y) (hm : ∫ y,θ y=1)
    {f : Space n → ℂ} (hf : MemLp f 2 volume) (hk : HasCompactSupport f)
    (j : Fin n) (g : Lp ℂ 2 (volume : Measure (Space n)))
    (hg : (hf.toLp f,g) ∈ (dbar j).graph) :
    (derivative j (schwartz volume hc hs hf hk)).toLp 2 volume=
      EuclideanMollifiers.mollify volume θ g := by
  have h := mollify_graph j θ hc.continuous hs hn hm hg
  rw [mollify_eq_schwartz volume hc hs hf hk] at h
  exact (dbar j).mem_graph_snd_inj (schwartz_graph j _) h rfl

theorem convolution_dbar_tendsto {n : ℕ} {ι : Type*} (θ : ι → Space n → ℝ)
    (hc : ∀ i,ContDiff ℝ ∞ (θ i)) (hs : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i y,0 ≤ θ i y) (hm : ∀ i,∫ y,θ i y=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hradius : ∀ i y,θ i y ≠ 0 → ‖y‖ ≤ r i)
    {f : Space n → ℂ} (hf : MemLp f 2 volume) (hk : HasCompactSupport f)
    (g : Fin n → Lp ℂ 2 (volume : Measure (Space n)))
    (hg : ∀ j,(hf.toLp f,g j) ∈ (dbar j).graph) :
    Tendsto (fun i ↦ ((schwartz volume (hc i) (hs i) hf hk).toLp 2 volume,
      fun j ↦ (derivative j (schwartz volume (hc i) (hs i) hf hk)).toLp 2 volume))
      l (𝓝 (hf.toLp f,g)) := by
  simp_rw [smooth_dbar _ _ (hn _) (hm _) hf hk _ _ (hg _),← mollify_eq_schwartz volume]
  exact (mollify_graph_tendsto n θ (fun i ↦ (hc i).continuous) hs hn hm l r hr hradius _ g hg).2

end ANNS.WirtingerMollifiers
