module

public import ANNS.ChapterI.AdditiveCoveringFrameCharts
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.LocallyConvex.Bounded

/-! # The smooth flat Riemannian metric induced by an additive covering

The actual differential of the projection defines the tangent frame.
Pulling the Euclidean inner product through this frame gives a positive
metric with the original fiber topology. In every covering chart its
coefficients are constant, proving smoothness of the native metric bundle.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle Bornology
open scoped ContDiff Manifold

namespace ANNS.AdditiveCovering

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup M] [TopologicalSpace M] (C : AdditiveCovering E M)

def flatInner (x : M) : letI := C.chartedSpace
    TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x →L[ℝ] ℝ := by
  let := C.chartedSpace
  exact ((C.tangentFrame x).arrowCongr
    ((C.tangentFrame x).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (innerSL ℝ)

theorem flatInner_apply (x : M) : letI := C.chartedSpace
    ∀ v w : TangentSpace 𝓘(ℝ,E) x,
    C.flatInner x v w=inner ℝ ((C.tangentFrame x).symm v) ((C.tangentFrame x).symm w) := by
  let := C.chartedSpace
  intro v w
  rfl

theorem flatInner_frame (x : M) (v w : E) : letI := C.chartedSpace
    C.flatInner x (C.tangentFrame x v) (C.tangentFrame x w)=inner ℝ v w := by
  let := C.chartedSpace
  simp only [C.flatInner_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem flatInner_bounded (x : M) : letI := C.chartedSpace
    IsVonNBounded ℝ {v : TangentSpace 𝓘(ℝ,E) x | C.flatInner x v v < 1} := by
  let := C.chartedSpace
  have he : {v : TangentSpace 𝓘(ℝ,E) x | C.flatInner x v v < 1}=
      C.tangentFrame x '' Metric.ball (0 : E) 1 := by
    ext v
    simp only [mem_ofPred_eq,flatInner_apply,real_inner_self_eq_norm_sq]
    constructor
    · intro h
      refine ⟨(C.tangentFrame x).symm v,?_,ContinuousLinearEquiv.apply_symm_apply _ _⟩
      rw [Metric.mem_ball,dist_zero_right]
      nlinarith [norm_nonneg ((C.tangentFrame x).symm v)]
    · rintro ⟨w,hw,rfl⟩
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      rw [Metric.mem_ball,dist_zero_right] at hw
      nlinarith [norm_nonneg w]
  rw [he]
  exact (NormedSpace.isVonNBounded_ball ℝ E 1).image (C.tangentFrame x).toContinuousLinearMap

def flatMetric : letI := C.chartedSpace
    letI := C.isManifold
    ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x) := by
  let := C.chartedSpace
  let := C.isManifold
  refine {
    inner := C.flatInner
    symm := fun x v w ↦ real_inner_comm _ _
    pos := ?_
    isVonNBounded := C.flatInner_bounded
    contMDiff := ?_ }
  · intro x v hv
    rw [C.flatInner_apply]
    exact real_inner_self_pos.mpr ((C.tangentFrame x).symm.map_ne_zero_iff.mpr hv)
  · intro a
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id,?_⟩
    apply (contMDiffAt_const (c := (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ))).congr_of_eventuallyEq
    filter_upwards [(C.chart a).open_source.mem_nhds (C.mem_chart_source a)] with x hx
    ext v w
    rw [inCoordinates_apply_eq₂ hx hx (mem_univ x)]
    simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,
      LinearMap.id_apply]
    simp only [← (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL_apply (R := ℝ) hx]
    change C.flatInner x
      ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ x v)
      ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ x w)=inner ℝ v w
    rw [C.tangentFrame_symmL a x hx]
    exact C.flatInner_frame x v w

end ANNS.AdditiveCovering
