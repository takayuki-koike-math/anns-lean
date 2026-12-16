module

public import Oka.ChartTests
public import Oka.WeakGerm

/-! Weak holomorphy on manifolds in local coordinates. -/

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
/-- Intrinsic local definition, with no chosen chart. -/
def WeakNear (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (S : Set X) (p : X) (f : X → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 p, z ∈ S →
    (∃ g, HolNear E g z ∧ ∀ᶠ w in 𝓝 z, w ∈ S → g w = f w) ∧ ‖f z‖ ≤ M

theorem WeakNear.near (h : WeakNear E S p f) : ∀ᶠ q in 𝓝 p, WeakNear E S q f := by
  obtain ⟨M,hm,he⟩ := h
  exact he.eventually_nhds.mono (fun _ hx => ⟨M,hm,hx⟩)

theorem WeakNear.congr (hf : WeakNear E S p f) (he : ∀ᶠ z in 𝓝 p, z ∈ S → f z = g z) :
    WeakNear E S p g := by
  obtain ⟨M,hm,h⟩ := hf
  refine ⟨M,hm,?_⟩
  filter_upwards [h,he.eventually_nhds] with z hz he' hzs
  obtain ⟨⟨a,ha,hae⟩,hb⟩ := hz hzs
  refine ⟨⟨a,ha,?_⟩,by rwa [← he'.self_of_nhds hzs]⟩
  filter_upwards [hae,he'] with w hw hw' hws using (hw hws).trans (hw' hws)

theorem weak_of_hol (S : Set X) (hf : HolNear E f p) : WeakNear E S p f := by
  refine ⟨‖f p‖+1,by positivity,?_⟩
  filter_upwards [hf.eventually_nhds,hf.self_of_nhds.continuousAt.norm.eventually_lt_const
    (lt_add_one _)] with z hz hb _ using ⟨⟨f,hz,Eventually.of_forall fun _ _ => rfl⟩,hb.le⟩

theorem weakNear_flat [FiniteDimensional ℂ E] {T : Set E} {a : E} {b : E → ℂ} :
    WeakNear E T a b ↔ WeakGerm T a b := by
  simp only [WeakNear,WeakGerm,FiniteMap.Regular,holNear_analytic]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem weak_in_coordinates (hq : q ∈ (chartAt E p).source) (hf : WeakNear E S q f) :
    WeakGerm ((chartAt E p).symm ⁻¹' S) (chartAt E p q) (f ∘ (chartAt E p).symm) := by
  let e := chartAt E p
  obtain ⟨M,hm,h⟩ := hf
  refine ⟨M,hm,?_⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source hq),
    (chart_inverse_tendsto hq).eventually h] with y hy h' hs
  obtain ⟨⟨b,hb,hbe⟩,hk⟩ := h' hs
  have ha := in_coordinates (p := p) (e.map_target hy) hb
  rw [show chartAt E p (e.symm y) = y from e.right_inv hy] at ha
  exact ⟨⟨b ∘ e.symm,ha,(e.continuousAt_symm hy).tendsto.eventually hbe⟩,hk⟩

theorem weak_from_coordinates (hq : q ∈ (chartAt E p).source) {u : E → ℂ}
    (hf : WeakGerm ((chartAt E p).symm ⁻¹' S) (chartAt E p q) u) :
    WeakNear E S q (u ∘ chartAt E p) := by
  let e := chartAt E p
  obtain ⟨M,hm,h⟩ := hf
  refine ⟨M,hm,?_⟩
  filter_upwards [e.open_source.mem_nhds hq,(e.continuousAt hq).tendsto.eventually h]
    with z hz h' hs
  obtain ⟨⟨b,hb,hbe⟩,hk⟩ := h' (show e z ∈ e.symm ⁻¹' S by rw [mem_preimage,e.left_inv hz]; exact hs)
  refine ⟨⟨b ∘ e,from_coordinates hz hb,?_⟩,hk⟩
  filter_upwards [e.open_source.mem_nhds hz,(e.continuousAt hz).tendsto.eventually hbe]
    with w hw hw' hs'
  exact hw' (show e w ∈ e.symm ⁻¹' S by rw [mem_preimage,e.left_inv hw]; exact hs')

theorem WeakNear.chart_iff (hq : q ∈ (chartAt E p).source) :
    WeakNear E S q f ↔ WeakGerm ((chartAt E p).symm ⁻¹' S) (chartAt E p q)
      (f ∘ (chartAt E p).symm) := by
  refine ⟨weak_in_coordinates hq,fun h => (weak_from_coordinates hq h).congr ?_⟩
  filter_upwards [(chartAt E p).open_source.mem_nhds hq] with z hz _
  simp only [Function.comp_apply,(chartAt E p).left_inv hz]

theorem WeakNear.add (hf : WeakNear E S p f) (hg : WeakNear E S p g) : WeakNear E S p (f+g) :=
  (chart_iff (mem_chart_source E p)).mpr ((weak_in_coordinates (mem_chart_source E p) hf).add
    (weak_in_coordinates (mem_chart_source E p) hg))

theorem WeakNear.mul (hf : WeakNear E S p f) (hg : WeakNear E S p g) : WeakNear E S p (f*g) :=
  (chart_iff (mem_chart_source E p)).mpr ((weak_in_coordinates (mem_chart_source E p) hf).mul
    (weak_in_coordinates (mem_chart_source E p) hg))

theorem WeakNear.neg (hf : WeakNear E S p f) : WeakNear E S p (-f) :=
  (chart_iff (mem_chart_source E p)).mpr (weak_in_coordinates (mem_chart_source E p) hf).neg

end Oka.Third
