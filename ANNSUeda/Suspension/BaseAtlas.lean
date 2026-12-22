module

public import ANNSUeda.Suspension.ZeroSection

/-! # ANNS IV.7. Holomorphic charts for quotients by translations. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS

namespace Translation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [AddCommGroup M] [TopologicalSpace M] (C : AdditiveCovering E M)

theorem chart_change (x y : E) :
    ContDiffOn ℂ ∞ ((C.liftChart x).symm.trans (C.liftChart y))
      ((C.liftChart x).symm.trans (C.liftChart y)).source := by
  let e := (C.liftChart x).symm.trans (C.liftChart y)
  have h : ∀ z ∈ e.source, C.projection (e z) = C.projection z := by
    intro z hz
    have hy : (C.liftChart x).symm z ∈ (C.liftChart y).source := hz.2
    simpa only [e,OpenPartialHomeomorph.trans_apply,C.liftChart_symm] using
      (C.liftChart y).left_inv hy
  intro z hz
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (C.lift_eventually_translation e.open_source e.continuousOn h hz)).contDiffWithinAt

theorem manifold : letI := C.chartedSpace; IsManifold 𝓘(ℂ,E) ∞ M := by
  let := C.chartedSpace
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x,rfl⟩ ⟨y,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,preimage_id,range_id,inter_univ] using chart_change C x y

theorem chart_maximal (x : E) :
    let := C.chartedSpace
    C.liftChart x ∈ IsManifold.maximalAtlas 𝓘(ℂ,E) ∞ M := by
  let := C.chartedSpace
  let := manifold C
  exact IsManifold.subset_maximalAtlas ⟨x,rfl⟩

theorem hol : letI := C.chartedSpace
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ C.projection := by
  let := C.chartedSpace
  let := manifold C
  intro x
  have hx : x ∈ (C.liftChart x).target := C.local_homeomorph.self_mem_localInverseAt_target
  have hc := contMDiffAt_symm_of_mem_maximalAtlas (chart_maximal C x) hx
  simpa only [C.liftChart_symm] using hc

end Translation

end
end ANNS.ChapterIV.Suspension
