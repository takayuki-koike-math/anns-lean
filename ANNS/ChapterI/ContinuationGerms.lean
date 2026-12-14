module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! # I.8.65. Propagation from Euclidean charts, including analytic sections. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.UniqueContinuation

open Filter Topology Metric
open scoped ContDiff
variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A solution on U has unique continuation on small balls around each point of U. -/
def Propagates (f : E → F) (U : Set E) : Prop :=
  ∀ x ∈ U,∃ r : ℝ,0 < r ∧ ball x r ⊆ U ∧
    ∀ y ∈ ball x r,f =ᶠ[𝓝 y] 0 → EqOn f 0 (ball x r)

theorem analytic_propagates {f : E → F} {U : Set E} (ho : IsOpen U)
    (hf : AnalyticOnNhd ℝ f U) : Propagates f U := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  exact ⟨r,hr,hs,fun _ hy he ↦ (hf.mono hs).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball x r).isPreconnected hy he⟩

/-- The coordinates need only detect vanishing in a local frame. -/
def HasCharts (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : X → Prop) :=
  ∀ x : X,∃ (e : OpenPartialHomeomorph X E) (f : E → F),x ∈ e.source ∧
    (∀ z ∈ e.source,p z ↔ f (e z)=0) ∧ Propagates f e.target

theorem propagate_global [PreconnectedSpace X] {p : X → Prop} (hc : HasCharts E F p)
    {x : X} (hx : ∀ᶠ z in 𝓝 x,p z) : ∀ z,p z := by
  let U := {y | ∀ᶠ z in 𝓝 y,p z}
  have ho : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hclosed : IsClosed U := by
    apply isClosed_of_closure_subset
    intro y hy
    obtain ⟨e,f,hey,hm,hf⟩ := hc y
    obtain ⟨r,hr,hs,he⟩ := hf _ (e.map_source hey)
    let V := e.source ∩ e ⁻¹' ball (e y) r
    have hV : V ∈ 𝓝 y := inter_mem (e.open_source.mem_nhds hey)
      ((e.continuousAt hey).preimage_mem_nhds (ball_mem_nhds _ hr))
    obtain ⟨z,hz,hp⟩ := mem_closure_iff_nhds.mp hy V hV
    have h0 : f =ᶠ[𝓝 (e z)] 0 := by
      have h' : ∀ᶠ w in 𝓝 (e.symm (e z)),p w := by rw [e.left_inv hz.1]; exact hp
      have ht := e.map_source hz.1
      filter_upwards [(e.continuousAt_symm ht).eventually h',e.open_target.mem_nhds ht]
        with w hw hw'
      have hh := (hm _ (e.map_target hw')).mp hw
      rwa [e.right_inv hw'] at hh
    have hg := he (e z) hz.2 h0
    change ∀ᶠ w in 𝓝 y,p w
    filter_upwards [hV] with w hw using (hm w hw.1).mpr (hg hw.2)
  intro z
  have hu := IsClopen.eq_univ (s:=U) ⟨hclosed,ho⟩ ⟨x,hx⟩
  have h : ∀ᶠ w in 𝓝 z,p w := show z ∈ U by rw [hu]; exact mem_univ _
  exact h.self_of_nhds

end ANNS.UniqueContinuation
