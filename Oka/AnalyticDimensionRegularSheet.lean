module

public import Oka.AnalyticDimensionSimpleRoot
public import Oka.PrimeCoherence

/-! The simple sheets of a primitive presentation have the same Krull dimension as the central germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second FiniteMap Third HolGerm Weak
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
variable {t : V → ℂ} {n : ℕ} {c : Fin (n+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

theorem sheet (H : Third.Chart π Z a t c d J) :
    ∀ᶠ z in 𝓝 a, z ∈ patch π Z d → dim Z z = dim Z a := by
  let F := graph π t
  have h := H.dom
  have hπ := h.hol.continuousAt.tendsto
  rw [h.center] at hπ
  filter_upwards [H.forward,H.model.contains.eventually_nhds,H.left.eventually_nhds,
    (h.graph_hol H.model.hol).eventually_analyticAt,hπ.eventually H.cover.near,
    (h.graph_tendsto H.model.hol).eventually H.right.eventually_nhds,
    h.hol.eventually_analyticAt] with z hz hzc hzl hza hzd hzr hπz hs
  have hg := hz hs
  obtain ⟨u,k,e,l,r⟩ := simple_inverse (q := F z) hzd.top hzd.coeff hg.1
    (hzd.sep.self_of_nhds hs.2)
  have hu := k.continuousAt.tendsto
  rw [e] at hu
  have hj := (hzr.self_of_nhds hg).1
  have hd : ∀ᶠ w in 𝓝 (F z), d w.1 ≠ 0 :=
    (hzd.analytic.comp_of_eq analyticAt_fst rfl).continuousAt.eventually_ne hs.2
  rw [dimension_dominant h]
  apply dimension_chart (σ := J ∘ u) hπz (hj.comp_of_eq k e) hs.1
  · filter_upwards [hzc,hzl,hza.continuousAt.tendsto.eventually l,
      hza.continuousAt.tendsto.eventually hd] with w hw hm hl he hw'
    exact (congrArg J (hl (hw hw'))).trans (hm ⟨hw',he⟩)
  filter_upwards [r,hu.eventually hzr,hu.eventually hd] with x hx hv hd'
  have a := hv ⟨hx.1,hd'⟩
  exact ⟨a.2.1.1,(congrArg Prod.fst a.2.2).trans hx.2⟩

theorem sheet_open (H : Third.Chart π Z a t c d J) :
    ∀ᶠ z in 𝓝 a, z ∈ patch π Z d →
      ∀ᶠ w in 𝓝 z, w ∈ Z → dim Z w = dim Z a := by
  have k := H.dom.hol.continuousAt.tendsto
  rw [H.dom.center] at k
  filter_upwards [(sheet H).eventually_nhds,H.dom.hol.eventually_analyticAt,
      k.eventually H.cover.near] with z l h c hz
  have u : ∀ᶠ w in 𝓝 z, d (π w) ≠ 0 :=
    (c.analytic.comp h).continuousAt.eventually_ne hz.2
  filter_upwards [l,u] with w hw hw' hwZ using hw ⟨hwZ,hw'⟩
end Oka.Grauert.AnalyticDimension
