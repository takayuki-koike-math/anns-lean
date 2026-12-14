module

public import ANNS.ChapterI.AdditiveCoveringManifold
public import ANNS.ChapterI.OrientedAtlasIntegration

/-! # Covering charts have identity transition derivatives and a proved orientation

This applies equally to restrictions of covering charts: their inverse
maps only have to be the actual projection. The determinant is proved to
be one from local translation, rather than assumed as atlas data.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace ANNS.AdditiveCovering

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup M] [TopologicalSpace M] (C : AdditiveCovering E M)

theorem transition_fderiv (c d : OpenPartialHomeomorph M E)
    (hc : ⇑c.symm=⇑C.projection) (hd : ⇑d.symm=⇑C.projection)
    {y : E} (hy : y ∈ (c.symm.trans d).source) :
    fderiv ℝ (c.symm.trans d) y=ContinuousLinearMap.id ℝ E := by
  let e := c.symm.trans d
  have hq (z : E) (hz : z ∈ e.source) : C.projection (e z)=C.projection z := by
    have h := d.left_inv hz.2
    change d.symm (d (c.symm z))=c.symm z at h
    rw [hd,hc] at h
    change C.projection (d (c.symm z))=C.projection z
    rw [hc]
    exact h
  have ht := C.lift_eventually_translation e.open_source e.continuousOn hq hy
  exact (((hasFDerivAt_id y).add_const (e y-y)).congr_of_eventuallyEq ht).fderiv

theorem transition_det [FiniteDimensional ℝ E] (c d : OpenPartialHomeomorph M E)
    (hc : ⇑c.symm=⇑C.projection) (hd : ⇑d.symm=⇑C.projection)
    {y : E} (hy : y ∈ (c.symm.trans d).source) : (fderiv ℝ (c.symm.trans d) y).det=1 := by
  rw [C.transition_fderiv c d hc hd hy]
  exact LinearMap.det_id

theorem orientedCover [FiniteDimensional ℝ E] : letI := C.chartedSpace
    OrientedAtlasIntegral.OrientedCover C.liftChart := by
  let := C.chartedSpace
  refine ⟨C.liftChart_mem_maximalAtlas,?_,?_⟩
  · intro x
    exact ⟨C.representative x,C.mem_chart_source x⟩
  · intro a b y hy
    rw [C.transition_det _ _ (C.liftChart_symm a) (C.liftChart_symm b) hy]
    norm_num

end ANNS.AdditiveCovering
