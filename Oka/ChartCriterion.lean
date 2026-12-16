module

public import Oka.WeakCharts

/-! Transport the two local criteria for coherence to a manifold. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
open AnalyticSheaf Second

variable {S Z : Set X} {p q : X} {f g : X → ℂ}
open SiteSections
def ChartCriterion (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (S : Set X) (p : X) :=
  (∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), (∀ i, WeakNear E S p (G i)) ∧
    ∀ᶠ q in 𝓝 p, ∀ f, WeakNear E S q f →
      ∃ a : I → X → ℂ, (∀ i, HolNear E (a i) q) ∧
        ∀ᶠ z in 𝓝 q, z ∈ S → f z = ∑ i, a i z * G i z) ∧
  (∀ {I : Type} [Fintype I] (F : I → X → ℂ), (∀ i, WeakNear E S p (F i)) →
    ChartGenerated E p (fun z v => z ∈ S → FiniteMap.LinearTest F z v))

theorem chart_criterion_flat [FiniteDimensional ℂ E] {T : Set E} {a : E} (h : CoherentAt T a) :
    ChartCriterion E T a := by
  constructor
  · simpa only [weakNear_flat,holNear_analytic,Uniform,Combination] using h.1
  · intro I _ F hF
    exact chartGenerated_of_generated (h.2 F (fun i => weakNear_flat.mp (hF i))).generated

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem chart_criterion (hq : q ∈ (chartAt E p).source)
    (h : CoherentAt ((chartAt E p).symm ⁻¹' S) (chartAt E p q)) :
    ChartCriterion E S q := by
  let e := chartAt E p
  constructor
  · obtain ⟨I,fi,G,hG,hgen⟩ := h.1
    refine ⟨I,fi,fun i => G i ∘ e,fun i => weak_from_coordinates hq (hG i),?_⟩
    filter_upwards [e.open_source.mem_nhds hq,(e.continuousAt hq).tendsto.eventually hgen]
      with z hz he f hf
    obtain ⟨b,hb,hbe⟩ := he _ (weak_in_coordinates hz hf)
    refine ⟨fun i => b i ∘ e,fun i => from_coordinates hz (hb i),?_⟩
    filter_upwards [e.open_source.mem_nhds hz,(e.continuousAt hz).tendsto.eventually hbe]
      with w hw hw' hs
    have h' := hw' (show e w ∈ e.symm ⁻¹' S by rw [mem_preimage,e.left_inv hw]; exact hs)
    simpa only [Function.comp_apply,e,(chartAt E p).left_inv hw] using h'
  · intro I _ F hF
    apply chart_generated hq
    exact (h.2 (fun i => F i ∘ e.symm) (fun i => weak_in_coordinates hq (hF i))).generated

end Oka.Third
