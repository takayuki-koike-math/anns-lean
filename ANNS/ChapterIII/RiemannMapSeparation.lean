module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # ANNS III.2.176. Isolated fibers and a quantitative circle separation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

theorem varies (ho : IsOpen U) (hi : InjOn f U) (hz : z ∈ U) :
    ∃ᶠ x in 𝓝 z, f x ≠ f z := by
  intro h
  obtain ⟨x,hx,hx',he⟩ := (((eventually_mem_nhdsWithin :
      ∀ᶠ x in 𝓝[≠] z,x ∈ ({z}ᶜ : Set ℂ))).and
      (((ho.eventually_mem hz).and h).filter_mono nhdsWithin_le_nhds)).exists
  exact hx (hi hx' hz (not_not.mp he))

theorem open_map (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hi : InjOn f U) (hz : z ∈ U) :
    𝓝 (f z) ≤ Filter.map f (𝓝 z) :=
  (hf z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left
    (fun e => varies ho hi hz (e.mono fun _ h => not_not.mpr h))

theorem separated (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U)
    (hn : ¬ EqOn f (fun _ => f z) U) {s : Set ℂ} (hs : s ∈ 𝓝 z) :
    ∃ r > 0, closedBall z r ⊆ U ∩ s ∧
      ∃ ε > (0 : ℝ), ∀ x ∈ sphere z r, ε ≤ ‖f x - f z‖ := by
  have h := (hf z hz).eventually_eq_or_eventually_ne
    (analyticAt_const (v:=f z))
  have e : ∀ᶠ x in 𝓝[≠] z, f x ≠ f z := h.resolve_left fun k =>
    hn (hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hz k)
  have ht := inter_mem (ho.mem_nhds hz) hs
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ht (eventually_nhdsWithin_iff.mp e))
  have hl : sphere z r ⊆ U := fun _ hx => (hr' (sphere_subset_closedBall hx)).1.1
  obtain ⟨a,ha,hm⟩ := (isCompact_sphere z r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    (f:=fun x => ‖f x - f z‖) ((hf.continuousOn.mono hl).sub continuousOn_const).norm
  have hn' : a ≠ z := by intro e'; rw [e'] at ha; simp at ha; exact hr.ne ha
  exact ⟨r,hr,fun _ hx => (hr' hx).1,_,norm_pos_iff.mpr
    (sub_ne_zero.mpr ((hr' (sphere_subset_closedBall ha)).2 hn')),fun _ hx => hm hx⟩

end ANNS.ChapterIII.Uniformization
