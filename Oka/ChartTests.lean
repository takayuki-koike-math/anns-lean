module

public import Oka.ChartRelations
public import Oka.Vanishing

/-! Pointwise tests with generators in complex manifold charts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.SiteSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
open AnalyticSheaf Second

variable {p q : X} {I : Type}

theorem holNear_analytic [FiniteDimensional ℂ E] {a : E} {b : E → ℂ} :
    HolNear E b a ↔ AnalyticAt ℂ b a := by
  constructor
  · intro h
    obtain ⟨U,hs,hu,ha⟩ := mem_nhds_iff.mp h
    exact (holomorphic_iff_analytic hu).mp (fun z hz => (hs hz).contMDiffWithinAt) a ha
  · intro h
    obtain ⟨U,hs,hu,ha⟩ := mem_nhds_iff.mp h.eventually_analyticAt
    exact holNear_of_open hu ((holomorphic_iff_analytic hu).mpr hs) ha

def ChartGenerated (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (p : X) (A : X → (I → ℂ) → Prop) : Prop :=
  ∃ (m : ℕ) (G : Fin m → I → X → ℂ), (∀ j i, HolNear E (G j i) p) ∧
    (∀ᶠ x in 𝓝 p, ∀ v, A x (combine G x v)) ∧
    ∀ᶠ q in 𝓝 p, ∀ f : I → X → ℂ, (∀ i, HolNear E (f i) q) →
      (∀ᶠ x in 𝓝 q, A x (fun i => f i x)) →
      ∃ c : Fin m → X → ℂ, (∀ j, HolNear E (c j) q) ∧
        ∀ᶠ x in 𝓝 q, ∀ i, f i x = combine G x (fun j => c j x) i

theorem chartGenerated_of_generated [FiniteDimensional ℂ E] {a : E} {A : E → (I → ℂ) → Prop}
    (h : Generated a A) : ChartGenerated E a A := by
  simpa only [ChartGenerated,Generated,holNear_analytic] using h

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem chart_generated {A : X → (I → ℂ) → Prop} (hq : q ∈ (chartAt E p).source)
    (h : Generated (chartAt E p q) (fun y => A ((chartAt E p).symm y))) :
    ChartGenerated E q A := by
  let e := chartAt E p
  have ht := (e.continuousAt hq).tendsto
  obtain ⟨m,G,hG,he,hgen⟩ := h
  refine ⟨m,fun j i x => G j i (e x),fun j i => from_coordinates hq (hG j i),?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds hq,ht.eventually he] with z hz hz' v
    change A z (combine G (e z) v)
    simpa only [e,(chartAt E p).left_inv hz] using hz' v
  · filter_upwards [e.open_source.mem_nhds hq,ht.eventually hgen] with z hz hz' f hf hf'
    obtain ⟨c,hc,hce⟩ := hz' (fun i y => f i (e.symm y)) (fun i => in_coordinates hz (hf i))
      ((chart_inverse_tendsto hz).eventually hf')
    refine ⟨fun j x => c j (e x),fun j => from_coordinates hz (hc j),?_⟩
    filter_upwards [e.open_source.mem_nhds hz,(e.continuousAt hz).tendsto.eventually hce]
      with w hw he' i
    simpa only [e.left_inv hw,combine] using he' i

end Oka.SiteSections
