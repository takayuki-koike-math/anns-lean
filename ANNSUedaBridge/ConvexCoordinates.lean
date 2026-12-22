module

public import ANNSUedaBridge.ConvexSublevel

/-! # ANNS V.3.6. A local test by a single holomorphic inequality. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterV.Pseudoconvexity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open TopologicalSpace Metric
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Cartan Cartan.Boundary
variable {X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {Z U W : Set X} {x : X} {n : ℕ} {z : ℂ} {r : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)


theorem of_sublevel {f : X → ℂ} {c : ℝ}
    (e : OpenPartialHomeomorph X (H n)) (hx : x ∈ e.source)
    (he : ContMDiffOn Iₑ 𝓘(ℂ,H n) ∞ e e.source)
    (hd : ContMDiffOn 𝓘(ℂ,H n) Iₑ ∞ e.symm e.target)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt Iₑ 𝓘(ℂ) ∞ f y)
    (h : ∀ᶠ y in 𝓝 x, y ∈ U ↔ ‖f y‖ < c) : At E U x := by
  have hn : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  obtain ⟨d,hp,hs⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_mem_set.mpr (e.open_target.mem_nhds (e.map_source hx))).and (hn.eventually hf))
  have hg : ContDiffOn ℂ ∞ (f ∘ e.symm) (ball (e x) d) := by
    intro z hz
    obtain ⟨ht,hb⟩ := hs z hz
    exact (contMDiffAt_iff_contDiffAt.mp
      (hb.comp z (hd.contMDiffAt (e.open_target.mem_nhds ht)))).contDiffWithinAt
  obtain ⟨V,hV,hc⟩ := cut hg c
  refine ⟨n,e,V,hx,he,hd,hV,?_⟩
  filter_upwards [h,e.open_source.mem_nhds hx,
    (e.continuousAt hx).eventually (ball_mem_nhds (e x) hp)] with y hy hy' he'
  rw [hc,comp_apply,e.left_inv hy',and_iff_right (show e y ∈ ball (e x) d from he')]
  exact hy

theorem chart [IsManifold Iₑ ∞ X] (j : E ≃L[ℂ] H n) (x : X) :
    ∃ e : OpenPartialHomeomorph X (H n), x ∈ e.source ∧
      ContMDiffOn Iₑ 𝓘(ℂ,H n) ∞ e e.source ∧ ContMDiffOn 𝓘(ℂ,H n) Iₑ ∞ e.symm e.target := by
  let a := chartAt E x
  refine ⟨a.transHomeomorph j.toHomeomorph,mem_chart_source E x,?_,?_⟩
  · exact (j.contDiff.contMDiff.comp_contMDiffOn
      (show ContMDiffOn Iₑ Iₑ ∞ a a.source from contMDiffOn_chart))
  exact (show ContMDiffOn Iₑ Iₑ ∞ a.symm a.target from contMDiffOn_chart_symm).comp
    j.symm.contDiff.contMDiff.contMDiffOn (fun _ h => h)

end
end ANNS.ChapterV.Pseudoconvexity
