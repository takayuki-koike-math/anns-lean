module

public import ANNS.ChapterI.HessianMatrix
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! # Coordinate invariance of Hessian inertia, following ANNS I.8.10

The positive and negative indices are the maximal dimensions of definite
subspaces, as defined and proved invariant under isometry by mathlib.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped ContDiff

namespace ANNS.HessianCoordinateChange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem inertia_invariant (e : OpenPartialHomeomorph E F)
    {f : F → ℝ} (hf : ContDiffOn ℝ 2 f e.target)
    (he : ContDiffOn ℝ 2 e e.source) (hi : ContDiffOn ℝ 2 e.symm e.target)
    {x : E} (hx : x ∈ e.source) (hcrit : fderiv ℝ f (e x)=0) :
    sigPos (bilinear (f ∘ e) x).toQuadraticMap = sigPos (bilinear f (e x)).toQuadraticMap ∧
    sigNeg (bilinear (f ∘ e) x).toQuadraticMap = sigNeg (bilinear f (e x)).toQuadraticMap := by
  obtain ⟨T,hT⟩ := isInvertible_fderiv e
    (he.differentiableOn (by norm_num)) (hi.differentiableOn (by norm_num)) hx
  have hQ : (bilinear (f ∘ e) x).toQuadraticMap =
      (bilinear f (e x)).toQuadraticMap.comp T.toLinearEquiv.toLinearMap := by
    apply QuadraticMap.ext
    intro u
    change hessian (f ∘ e) x u u=hessian f (e x) (T u) (T u)
    have h := pullback_at_critical e.open_target e.open_source hf he e.mapsTo hx hcrit u u
    rw [← hT] at h
    exact h
  have hequiv : (bilinear f (e x)).toQuadraticMap.Equivalent
      (bilinear (f ∘ e) x).toQuadraticMap := by
    rw [hQ]
    exact ⟨(bilinear f (e x)).toQuadraticMap.isometryEquivOfCompLinearEquiv T.toLinearEquiv⟩
  exact ⟨hequiv.sigPos_eq.symm,hequiv.sigNeg_eq.symm⟩

end ANNS.HessianCoordinateChange
