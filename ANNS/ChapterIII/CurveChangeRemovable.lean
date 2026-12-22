module

public import ANNS.ChapterIII.CurveChangeExistence

/-! # ANNS III.2.142. Continuous extensions across a discrete set on a smooth curve are holomorphic -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Atlas
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    (a : A.Pure 1) (x : X) {y : X}

include a in
theorem scalar_removable {f : X → ℂ} (hc : ContinuousAt f x)
    (hg : ∀ᶠ y in 𝓝[≠] x,A.Good f y) : A.Good f x := by
  apply (disk_good a x (here a x)).mpr
  let d := disk a x
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [(disk_symm_punctured a x).eventually hg,
      mem_nhdsWithin_of_mem_nhds (d.open_target.mem_nhds (d.map_source (here a x)))] with z hz ht
    have h : AnalyticAt ℂ (f ∘ d.symm) (d (d.symm z)) := (disk_good a x (d.map_target ht)).mp hz
    rw [d.right_inv ht] at h
    exact h.differentiableAt
  exact hc.comp_of_eq (d.continuousAt_symm (d.map_source (here a x))) (d.left_inv (here a x))

include a in
theorem removable {f : X → Y} (hc : ContinuousAt f x)
    (hg : ∀ᶠ y in 𝓝[≠] x,A.RegularAt B f y) : A.RegularAt B f x := by
  let e := B.chart (f x)
  have hx := B.mem (f x)
  apply (Atlas.regularAt_iff (B.admits_chart (f x)) hx).mpr
  refine ⟨hc,fun i => scalar_removable a x ?_ ?_⟩
  · exact (continuous_apply i).continuousAt.comp ((e.e.continuousAt hx).comp hc)
  filter_upwards [hg, (hc.eventually (e.e.open_source.eventually_mem hx)).filter_mono
    nhdsWithin_le_nhds] with y hy ht
  exact ((Atlas.regularAt_iff (B.admits_chart (f x)) ht).mp hy).2 i

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange