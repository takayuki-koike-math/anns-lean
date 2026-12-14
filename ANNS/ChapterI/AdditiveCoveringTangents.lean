module

public import ANNS.ChapterI.AdditiveCoveringManifold
public import ANNS.ChapterI.ChartTangentMaps

/-! # Intrinsic tangent frames on additive quotients

The derivative of the covering projection is the same at two lifts of one
point. Each derivative is an isomorphism, giving a genuine tangent frame
without identifying tangent spaces solely by their underlying type.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace ANNS.AdditiveCovering

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup M] [TopologicalSpace M] (C : AdditiveCovering E M)

theorem projection_derivative_lift_independent {x y : E} (hxy : C.projection x=C.projection y) :
    letI := C.chartedSpace
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.projection x=mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.projection y := by
  let := C.chartedSpace
  let := C.isManifold
  have he : C.projection ∘ (fun z : E ↦ z+(y-x))=C.projection := by
    funext z
    simp only [comp_apply,map_add,map_sub,← hxy,sub_self,add_zero]
  have H := mfderiv_comp x
    ((C.projection_contMDiff.mdifferentiable (by simp)) (x+(y-x)))
    (((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun z : E ↦ z+(y-x))).differentiable (by simp)) x).mdifferentiableAt
  simp only [id_eq] at H
  have ht : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun z : E ↦ z+(y-x)) x=ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun z : E ↦ z+(y-x)) x=ContinuousLinearMap.id ℝ E
    simpa only [id_eq] using ((hasFDerivAt_id x).add_const (y-x)).fderiv
  have hbase : x+(y-x)=y := by abel
  calc
    _ = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (C.projection ∘ (fun z : E ↦ z+(y-x))) x := by rw [he]
    _ = (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.projection (x+(y-x))).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun z : E ↦ z+(y-x)) x) := H
    _ = _ := by
      rw [ht]
      apply ContinuousLinearMap.ext
      intro v
      change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.projection (x+(y-x))) v=_
      erw [hbase]
      rfl

def tangentFrame (x : M) :
    letI := C.chartedSpace
    E ≃L[ℝ] TangentSpace 𝓘(ℝ,E) x := by
  let := C.chartedSpace
  let := C.isManifold
  exact (ChartTangentMaps.chart_mdifferentiable (C.liftChart (C.representative x))
    (C.liftChart_mem_maximalAtlas (C.representative x))).symm.mfderiv
      C.local_homeomorph.self_mem_localInverseAt_target

theorem tangentFrame_eq_projection (x : M) {y : E} (hy : C.projection y=x) :
    letI := C.chartedSpace
    (C.tangentFrame x).toContinuousLinearMap=mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.projection y := by
  let := C.chartedSpace
  let := C.isManifold
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (C.liftChart (C.representative x)).symm (C.representative x)=_
  rw [C.liftChart_symm]
  exact C.projection_derivative_lift_independent ((C.projection_representative x).trans hy.symm)

end ANNS.AdditiveCovering
