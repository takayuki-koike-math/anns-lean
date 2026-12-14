module

public import ANNS.ChapterI.SmoothModelMaps

/-! # Transporting manifold structure along a local homeomorphism -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothModels

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] {p : Y → X} (hp : IsLocalHomeomorph p)

def overBase : Presentation Y E Y X where
  piece y := (hp.localInverseAt y).symm
  covers y := ⟨y,hp.self_mem_localInverseAt_target⟩
  changes i j := by
    apply contMDiffOn_id.congr
    intro z hz
    change (hp.localInverseAt j).symm (hp.localInverseAt i z)=z
    rw [(hp.localInverseAt_symm j).trans (hp.localInverseAt_symm i).symm]
    exact (hp.localInverseAt i).left_inv hz.1

theorem over_smooth : letI := (overBase E hp).chartedSpace
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p := by
  let := (overBase E hp).chartedSpace
  intro y
  have h := ((overBase E hp).smooth_piece y).contMDiffAt
    ((hp.localInverseAt y).open_target.mem_nhds hp.self_mem_localInverseAt_target)
  rwa [show ⇑((overBase E hp).piece y)=p from hp.localInverseAt_symm y] at h

/-- A map into a covering is smooth if it is continuous with smooth projection. -/
theorem over_lift {D Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Z] [ChartedSpace D Z] {u : Z → Y} (hu : Continuous u)
    (h : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (p ∘ u)) : letI := (overBase E hp).chartedSpace
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ u := by
  let := (overBase E hp).chartedSpace
  let := (overBase E hp).isManifold
  intro z
  let e := (overBase E hp).piece (u z)
  have hx : u z ∈ e.source := hp.self_mem_localInverseAt_target
  have he : ⇑e=p := hp.localInverseAt_symm (u z)
  have hm : (p ∘ u) z ∈ e.target := by rw [← he];exact e.map_source hx
  have hl : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target := (overBase E hp).smooth_inverse (u z)
  apply ((hl.contMDiffAt (e.open_target.mem_nhds hm)).comp z (h z)).congr_of_eventuallyEq
  filter_upwards [hu.continuousAt.eventually (e.open_source.eventually_mem hx)] with w hw
  rw [← he]
  exact (e.left_inv hw).symm

end ANNS.SmoothModels
