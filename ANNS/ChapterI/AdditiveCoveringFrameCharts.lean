module

public import ANNS.ChapterI.AdditiveCoveringTangents
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # The intrinsic quotient tangent frame in every covering chart

The frame defined by the differential of the covering projection equals the
inverse tangent of each covering chart. Thus its coordinates, including
the coordinates used by the native tangent-bundle trivialization, are the
constant identity frame.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle
open scoped ContDiff Manifold

namespace ANNS.AdditiveCovering

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup M] [TopologicalSpace M] (C : AdditiveCovering E M)

theorem tangentFrame_of_projection_inverse (c : OpenPartialHomeomorph M E)
    (hc : ⇑c.symm=⇑C.projection) (x : M) (hx : x ∈ c.source) :
    letI := C.chartedSpace
    (C.tangentFrame x).toContinuousLinearMap=ChartTangentMaps.inverseTangent c (c x) := by
  let := C.chartedSpace
  have hq : C.projection (c x)=x := by
    rw [← hc]
    exact c.left_inv hx
  rw [C.tangentFrame_eq_projection x hq]
  unfold ChartTangentMaps.inverseTangent
  rw [hc]

theorem tangentFrame_liftChart (a : E) (x : M) (hx : x ∈ (C.liftChart a).source) :
    letI := C.chartedSpace
    (C.tangentFrame x).toContinuousLinearMap=
      ChartTangentMaps.inverseTangent (C.liftChart a) (C.liftChart a x) := by
  let := C.chartedSpace
  let := C.isManifold
  have hq : C.projection (C.liftChart a x)=x := by
    rw [← C.liftChart_symm a]
    exact (C.liftChart a).left_inv hx
  rw [C.tangentFrame_eq_projection x hq]
  unfold ChartTangentMaps.inverseTangent
  rw [C.liftChart_symm]

theorem tangentFrame_chartAt (a x : M) :
    letI := C.chartedSpace
    x ∈ (chartAt E a).source →
    (C.tangentFrame x).toContinuousLinearMap=
      ChartTangentMaps.inverseTangent (chartAt E a) (chartAt E a x) := by
  let := C.chartedSpace
  intro hx
  exact C.tangentFrame_liftChart (C.representative a) x hx

theorem tangentFrame_symmL (a x : M) :
    letI := C.chartedSpace
    letI := C.isManifold
    x ∈ (chartAt E a).source →
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ x=
      (C.tangentFrame x).toContinuousLinearMap := by
  let := C.chartedSpace
  let := C.isManifold
  intro hx
  rw [TangentBundle.symmL_trivializationAt hx]
  rw [C.tangentFrame_chartAt a x hx]
  simp only [extChartAt,OpenPartialHomeomorph.extend,mfld_simps]
  rfl

end ANNS.AdditiveCovering
