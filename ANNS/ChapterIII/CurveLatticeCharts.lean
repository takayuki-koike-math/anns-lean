module

public import ANNS.ChapterIII.CurveFullPeriods

/-! # ANNS III.2.178. Complex coordinates of the torus projection and its local sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open ANNS ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Elliptic
variable (L : Submodule ℤ ℂ) [DiscreteTopology L]

abbrev project : ℂ → Curve L := QuotientAddGroup.mk

theorem project_regular : line.Regular (Elliptic.model L) (project L) := by
  intro z
  let C := uniformize L
  let c := C.chart (project L z)
  let U := C.projection ⁻¹' c.source
  have ho : IsOpen U := c.open_source.preimage C.local_homeomorph.continuous
  have hc : ContinuousOn (c ∘ C.projection) U :=
    c.continuousOn.comp C.local_homeomorph.continuous.continuousOn (mapsTo_preimage _ _)
  have he : ∀ w ∈ U, C.projection (c (C.projection w)) = C.projection w := by
    intro w hw
    have hr := c.left_inv hw
    simpa only [c,AdditiveCovering.chart,C.liftChart_symm] using hr
  have hm : lineHomeo z ∈ U := C.mem_chart_source (project L z)
  refine ⟨QuotientAddGroup.continuous_mk.continuousAt,?_⟩
  change AnalyticAt ℂ (c ∘ C.projection) (lineHomeo z)
  exact (analyticAt_id.add analyticAt_const).congr (C.lift_eventually_translation ho hc he hm).symm

def representative (x y : Curve L) : ℂ :=
  toPlane ((uniformize L).chart x y)

theorem representative_regular (x : Curve L) :
    (Elliptic.model L).RegularAt line (representative L x) x := by
  apply line_iff.mpr
  let c := (uniformize L).chart x
  change AnalyticAt ℂ ((representative L x) ∘ c.symm) (c x)
  apply (toPlane.analyticAt (c x)).congr
  filter_upwards [c.open_target.mem_nhds (c.map_source ((uniformize L).mem_chart_source x))]
    with y hy
  exact congrArg toPlane (c.right_inv hy).symm

theorem project_representative (x : Curve L) :
    project L ∘ representative L x =ᶠ[𝓝 x] id := by
  let C := uniformize L
  let c := C.chart x
  filter_upwards [c.open_source.mem_nhds (C.mem_chart_source x)] with y hy
  change C.projection (c y) = y
  simpa only [c,AdditiveCovering.chart,C.liftChart_symm] using c.left_inv hy

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
