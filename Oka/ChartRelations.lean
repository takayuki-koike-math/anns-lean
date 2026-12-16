module

public import Oka.SectionValues
public import Oka.Induction
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Local holomorphy and relation generators in an arbitrary complex manifold chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.AnalyticSheaf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]


def HolNear (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (f : X → ℂ) (p : X) : Prop :=
  ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f q

theorem holNear_of_open {U : Set X} (hU : IsOpen U) {f : X → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f U) {p : X} (hp : p ∈ U) : HolNear E f p := by
  filter_upwards [hU.mem_nhds hp] with q hq using hf.contMDiffAt (hU.mem_nhds hq)

theorem holNear_section (D : Opens X) (U : Opens D) (s : Section (E := E) D univ U)
    (p : X) (hp : p ∈ ambientOpen D U) : HolNear E (functionOfSection D U s) p :=
  holNear_of_open (ambientOpen D U).isOpen (functionOfSection_holomorphic D U s) hp

def sectionOfNear (D : Opens X) (U : Opens D) (f : X → ℂ)
    (h : ∀ p ∈ ambientOpen D U, HolNear E f p) : Section (E := E) D univ U :=
  sectionOfFunction D U f (fun p hp => (h p hp).self_of_nhds.contMDiffWithinAt)

structure LocalRelations (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] {I : Type} [Fintype I] (f : I → X → ℂ) (p : X) where
  domain : Set X
  isOpen : IsOpen domain
  point_mem : p ∈ domain
  count : ℕ
  generator : Fin count → I → X → ℂ
  generator_analytic : ∀ l i q, q ∈ domain → HolNear E (generator l i) q
  relation : ∀ l z, z ∈ domain → (∑ i, f i z * generator l i z) = 0
  local_combination : ∀ q, q ∈ domain → ∀ g : I → X → ℂ,
    (∀ i, HolNear E (g i) q) → (∀ᶠ z in 𝓝 q, ∑ i, f i z * g i z = 0) →
    ∃ c : Fin count → X → ℂ, (∀ l, HolNear E (c l) q) ∧
      ∀ᶠ z in 𝓝 q, ∀ i, g i z = ∑ l, c l z * generator l i z

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]

omit [NormedSpace ℂ E] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem chart_inverse_tendsto {e : OpenPartialHomeomorph X E} {q : X}
    (hq : q ∈ e.source) : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
  simpa only [e.left_inv hq] using (e.continuousAt_symm (e.map_source hq)).tendsto

theorem in_coordinates {p q : X} (hq : q ∈ (chartAt E p).source)
    {f : X → ℂ} (hf : HolNear E f q) :
    AnalyticAt ℂ (fun y => f ((chartAt E p).symm y)) (chartAt E p q) := by
  let e := chartAt E p
  have he : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hh := (chart_inverse_tendsto hq).eventually hf
  obtain ⟨U, hsub, hU, hpU⟩ := mem_nhds_iff.mp
    (hh.and (show ∀ᶠ y in 𝓝 (e q), y ∈ e.target from e.open_target.mem_nhds (e.map_source hq)))
  apply (holomorphic_iff_analytic hU).mp _ _ hpU
  intro y hy
  exact ((hsub hy).1.comp y (he.contMDiffAt (e.open_target.mem_nhds (hsub hy).2))).contMDiffWithinAt

theorem from_coordinates {p q : X} (hq : q ∈ (chartAt E p).source)
    {f : E → ℂ} (hf : AnalyticAt ℂ f (chartAt E p q)) :
    HolNear E (fun x => f (chartAt E p x)) q := by
  let e := chartAt E p
  have he : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ e e.source := contMDiffOn_chart
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
  have hF := (holomorphic_iff_analytic (f := f) hU).mpr hUsub
  filter_upwards [e.open_source.mem_nhds hq,
    (e.continuousAt hq).preimage_mem_nhds (hU.mem_nhds hpU)] with x hx hx'
  exact (hF.contMDiffAt (hU.mem_nhds hx')).comp x
    (he.contMDiffAt (e.open_source.mem_nhds hx))

theorem exists_localRelations {I : Type} [Fintype I] (f : I → X → ℂ) (p : X)
    (hf : ∀ i, HolNear E (f i) p) : Nonempty (LocalRelations E f p) := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨D⟩ := exists_relationGenerators (fun i y => f i (e.symm y)) (e p)
    (fun i => in_coordinates hp (hf i))
  let U := e.source ∩ e ⁻¹' D.domain
  have hU : IsOpen U := e.isOpen_inter_preimage D.isOpen
  refine ⟨{ domain := U, isOpen := hU, point_mem := ⟨hp, D.point_mem⟩,
            count := D.count, generator := fun l i z => D.generator l i (e z),
            generator_analytic := fun l i q hq =>
              from_coordinates (p := p) hq.1 (D.generator_analytic l i (e q) hq.2),
            relation := ?_, local_combination := ?_ }⟩
  · intro l z hz
    simpa only [e.left_inv hz.1] using D.relation l (e z) hz.2
  · intro q hq g hg hr
    obtain ⟨c, hc, hcomb⟩ := D.local_combination (e q) hq.2 (fun i y => g i (e.symm y))
      (fun i => in_coordinates hq.1 (hg i)) ((chart_inverse_tendsto hq.1).eventually hr)
    refine ⟨fun l z => c l (e z), fun l => from_coordinates (p := p) hq.1 (hc l), ?_⟩
    filter_upwards [e.open_source.mem_nhds hq.1, (e.continuousAt hq.1).tendsto.eventually hcomb]
      with z hz he i
    simpa only [e.left_inv hz] using he i

end Oka.AnalyticSheaf
