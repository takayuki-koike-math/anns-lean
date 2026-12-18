module

public import Oka.AnalyticGermVariation
public import Oka.AnalyticGermRing
public import Oka.NormalizeExists
public import Oka.NormalizeTransition

/-! Divided differences over an arbitrary reduced analytic space, in charts of the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan
variable {X : Type} [TopologicalSpace X] {A : Functions X} {x : X}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {f : W → ℂ} {b : X → W} {I : Type} [Fintype I]

theorem variation_hol (a : Atlas A) (v : I → W) (δ : I → X → ℂ)
    (hb : VectorHol A x b) (hf : AnalyticAt ℂ f (b x))
    (hd : ∀ i, Hol A x (δ i)) (hz : ∀ i, δ i x = 0) :
    ∃ c : I → X → ℂ, (∀ i, Hol A x (c i)) ∧
      ∀ᶠ y in 𝓝 x, f (b y + ∑ i, δ i y • v i) - f (b y) = ∑ i, c i y * δ i y := by
  obtain ⟨n,Z,u,r,m⟩ := exists_model a x
  obtain ⟨g,hg,eg⟩ := m.atPoint.vector hb
  choose d h e using fun i => (m.atPoint.represent _).mp (hd i)
  have hfg : AnalyticAt ℂ f (g (u x)) := by
    rw [show g (u x) = b x from eg.self_of_nhds.symm]
    exact hf
  have z (i : I) : d i (u x) = 0 := (e i).self_of_nhds.symm.trans (hz i)
  obtain ⟨c,hc,l⟩ := variation v d hg hfg h z
  refine ⟨fun i => c i ∘ u,fun i => m.atPoint.pull (hc i),?_⟩
  filter_upwards [eg,eventually_all.mpr e] with y hy ey
  simp only [hy,ey,Function.comp_apply]
  exact l (u y)

theorem variation_mem (a : Atlas A) (v : I → W) {δ : I → X → ℂ}
    {r : I → baseStalk A x} {s : baseStalk A x}
    (hb : VectorHol A x b) (hf : AnalyticAt ℂ f (b x))
    (hd : ∀ i, Rep A (r i) (δ i)) (hz : ∀ i, δ i x = 0)
    (hs : Rep A s (fun y => f (b y + ∑ i, δ i y • v i) - f (b y))) :
    s ∈ Ideal.span (range r) := by
  obtain ⟨c,hc,k⟩ := variation_hol a v δ hb hf (fun i => (hd i).hol) hz
  choose z h using fun i => of_hol (hc i)
  have e : s = ∑ i, z i * r i :=
    (hs.congr k).unique (rep_sum Finset.univ (fun i _ => (h i).mul (hd i)))
  rw [e]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span (mem_range_self i))
end Oka.Grauert.AnalyticGerm
