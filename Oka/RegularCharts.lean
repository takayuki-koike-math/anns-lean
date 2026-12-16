module

public import Oka.SmoothExtension
public import Oka.ChartCriterion

/-! Invariance of the regular locus and weak coherence under changes of holomorphic coordinates. -/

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
/-- The regular locus using the chart centred at each point. -/
def regularLocus (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (Z : Set X) : Set X :=
  {q | chartAt E q q ∈ smooth ((chartAt E q).symm ⁻¹' Z)}

theorem CoherentAt.congr {U T : Set E} {a : E} (h : CoherentAt U a)
    (he : ∀ᶠ z in 𝓝 a, z ∈ U ↔ z ∈ T) : CoherentAt T a := by
  constructor
  · obtain ⟨I,fi,G,hG,hgen⟩ := h.1
    refine ⟨I,fi,G,fun i => (hG i).restrict (he.mono fun _ h => h.mpr),?_⟩
    filter_upwards [he.eventually_nhds,hgen] with z hz hg f hf
    obtain ⟨b,hb,hbe⟩ := hg _ (hf.restrict (hz.mono fun _ h => h.mp))
    refine ⟨b,hb,?_⟩
    filter_upwards [hbe,hz] with x hx hx' hs using hx (hx'.mpr hs)
  · intro I _ F hF
    apply FiniteMap.restrict_congr (h.2 F (fun i => (hF i).restrict (he.mono fun _ h => h.mp)))
    filter_upwards [he] with z hz _ using ⟨fun h hz' => h (hz.mpr hz'),fun h hz' => h (hz.mp hz')⟩

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {r : X}

theorem transition_analytic (hp : q ∈ (chartAt E p).source) (hr : q ∈ (chartAt E r).source) :
    AnalyticAt ℂ (chartAt E r ∘ (chartAt E p).symm) (chartAt E p q) := by
  let L := Module.finBasis ℂ E
  let F := chartAt E r ∘ (chartAt E p).symm
  let A := fun i y => L.coord i (F y) • L i
  have ha (i) : AnalyticAt ℂ (A i) (chartAt E p q) := by
    have h : AnalyticAt ℂ (L.coord i) (chartAt E r q) :=
      (LinearMap.toContinuousLinearMap (L.coord i)).analyticAt _
    exact (in_coordinates hp (from_coordinates hr h)).smul analyticAt_const
  have he : F = ∑ i, A i := by
    funext y
    rw [Finset.sum_apply]
    exact (L.sum_repr (F y)).symm
  change AnalyticAt ℂ F _
  rw [he]
  exact Finset.analyticAt_sum _ (fun i _ => ha i)

theorem smooth_transition (hp : q ∈ (chartAt E p).source) (hr : q ∈ (chartAt E r).source)
    (hz : chartAt E p q ∈ smooth ((chartAt E p).symm ⁻¹' Z)) :
    chartAt E r q ∈ smooth ((chartAt E r).symm ⁻¹' Z) := by
  let e := chartAt E p
  let l := chartAt E r
  let u := l ∘ e.symm
  let v := e ∘ l.symm
  obtain ⟨hz,ρ,hρ,he⟩ := hz
  have hu : AnalyticAt ℂ u (e q) := transition_analytic hp hr
  have hv : AnalyticAt ℂ v (l q) := transition_analytic hr hp
  have hvq : v (l q) = e q := congrArg e (l.left_inv hr)
  have ht := hv.continuousAt.tendsto
  rw [hvq] at ht
  have ha : AnalyticAt ℂ (ρ ∘ v) (l q) := hρ.comp_of_eq hv hvq
  have hf : (ρ ∘ v) (l q) = e q := (congrArg ρ hvq).trans (he.self_of_nhds.2 hz)
  have ht' := ha.continuousAt.tendsto
  rw [hf] at ht'
  have hc : ∀ᶠ z in 𝓝 (e q), l.symm (u z) = e.symm z :=
    ((chart_inverse_tendsto hp).eventually (l.open_source.mem_nhds hr)).mono
      fun _ h' => l.left_inv h'
  have hd : ∀ᶠ z in 𝓝 (l q), e.symm (v z) = l.symm z :=
    ((chart_inverse_tendsto hr).eventually (e.open_source.mem_nhds hp)).mono
      fun _ h' => e.left_inv h'
  change e.symm (e q) ∈ Z at hz
  change l.symm (l q) ∈ Z ∧ _
  refine ⟨by rw [l.left_inv hr,← e.left_inv hp]; exact hz,
    u ∘ ρ ∘ v,hu.comp_of_eq ha hf,?_⟩
  filter_upwards [ht.eventually he,ht'.eventually hc,hd,l.open_target.mem_nhds (l.map_source hr)]
    with z hz' hc' hd' ht
  constructor
  · change l.symm (u ((ρ ∘ v) z)) ∈ Z
    rw [hc']
    exact hz'.1
  · intro h'
    have hm : e.symm (v z) ∈ Z := hd'.symm ▸ (show l.symm z ∈ Z from h')
    change u (ρ (v z)) = z
    rw [hz'.2 hm]
    exact (congrArg l hd').trans (l.right_inv ht)

theorem regular_in_chart (hq : q ∈ (chartAt E p).source) :
    q ∈ regularLocus E Z ↔ chartAt E p q ∈ smooth ((chartAt E p).symm ⁻¹' Z) :=
  ⟨smooth_transition (mem_chart_source E q) hq,smooth_transition hq (mem_chart_source E q)⟩

theorem regular_chart_germ (hq : q ∈ (chartAt E p).source) :
    ∀ᶠ y in 𝓝 (chartAt E p q), y ∈ smooth ((chartAt E p).symm ⁻¹' Z) ↔
      y ∈ (chartAt E p).symm ⁻¹' regularLocus E Z := by
  let e := chartAt E p
  filter_upwards [e.open_target.mem_nhds (e.map_source hq)] with y hy
  have h := (regular_in_chart (Z := Z) (p := p) (e.map_target hy)).symm
  rw [show chartAt E p (e.symm y) = y from e.right_inv hy] at h
  exact h

end Oka.Third
