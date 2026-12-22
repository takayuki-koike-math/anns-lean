module

public import ANNS.ChapterIII.PlanarRungeSeries

/-! # ANNS III.2, p. 518. Connected complement and polynomial Runge approximation. -/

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
open scoped ContinuousMap
namespace ANNS.ChapterIII.PlanarRunge

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

variable {K : Set ℂ} {c : ℂ}

theorem all_kernels [CompactSpace K] (hc : IsPreconnected Kᶜ) :
    ∀ z ∉ K,kernel K z ∈ (polys K).topologicalClosure := by
  let T := (polys K).topologicalClosure
  let _ : IsClosed (T : Set C(K,ℂ)) := (polys K).isClosed_topologicalClosure
  let L := T.mkQL
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr ‹CompactSpace K›
  have ha : AnalyticOnNhd ℂ (L ∘ kernel K) Kᶜ :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (L.differentiableAt.comp z (derivative_kernel hz)).differentiableWithinAt)
      hk.isClosed.isOpen_compl
  let a : ℂ := ((‖coord K‖+1:ℝ):ℂ)
  have h : ‖coord K‖ < ‖a‖ := by
    rw [show a = ((‖coord K‖+1:ℝ):ℂ) from rfl, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact lt_add_one _
  have he : (L ∘ kernel K) =ᶠ[𝓝 a] 0 := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds h)] with z hz
    exact (Submodule.Quotient.mk_eq_zero T).mpr (large hz)
  intro z hz
  exact (Submodule.Quotient.mk_eq_zero T).mp
    (ha.eqOn_of_preconnected_of_eventuallyEq (g:=0) (fun _ _ => analyticAt_const)
      hc (large_out h) he hz)

/-- Runge on a compact set with connected complement, including the empty compactum. -/
theorem runge_polynomial (hK : IsCompact K) (hc : IsPreconnected Kᶜ)
    (hf : AnalyticOnNhd ℂ f K) (hr : 0 < r) :
    ∃ p : Polynomial ℂ,∀ z ∈ K, ‖f z - p.eval z‖ < r := by
  let _ := isCompact_iff_compactSpace.mp hK
  obtain ⟨u,⟨p,h⟩,he⟩ := approx hf (polys K) (all_kernels hc) hr
  exact ⟨p,fun z hz => by rw [← h ⟨z,hz⟩]; exact he ⟨z,hz⟩⟩

end ANNS.ChapterIII.PlanarRunge
