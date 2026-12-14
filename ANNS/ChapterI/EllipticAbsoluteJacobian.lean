module

public import ANNS.ChapterI.EllipticSymbolInverse

/-! # Smoothness of the absolute Jacobian on arbitrary coordinate overlaps

Both orientations are allowed. We use the local inverse to exclude zeros of the determinant.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}


theorem chart_det_smooth {U : Set (Chart n)} {L : Chart n → Chart n →L[ℝ] Chart n}
    (hL : ContDiffOn ℝ ∞ L U) : ContDiffOn ℝ ∞ (fun y ↦ (L y).det) U := by
  simp only [ContinuousLinearMap.det,← LinearMap.det_toMatrix',Matrix.det_apply',
    LinearMap.toMatrix'_apply]
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  suffices hp : ∀ s : Finset (Fin n),ContDiffOn ℝ ∞
      (fun y ↦ ∏ i ∈ s,L y (Pi.single i 1) (σ i)) U from hp _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (contDiffOn_pi.mp (hL.clm_apply (contDiffOn_const (c := Pi.single i 1))) (σ i)).mul ih

variable (e : OpenPartialHomeomorph (Chart n) (Chart n))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)

include he hi in
theorem chart_det_ne {y : Chart n} (hy : y ∈ e.source) : (fderiv ℝ e y).det ≠ 0 := by
  have hd := (he.contDiffAt (e.open_source.mem_nhds hy)).differentiableAt (by simp)
  have hd' := (hi.contDiffAt (e.open_target.mem_nhds (e.mapsTo hy))).differentiableAt (by simp)
  have hid : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ (Chart n)) y :=
    (hasFDerivAt_id _).congr_of_eventuallyEq
      (eventually_of_mem (e.open_source.mem_nhds hy) (fun _ hx ↦ e.left_inv hx))
  have hl : ((fderiv ℝ e.symm (e y)).toLinearMap.comp (fderiv ℝ e y).toLinearMap) =
      LinearMap.id := congrArg ContinuousLinearMap.toLinearMap
        ((hd'.hasFDerivAt.comp y hd.hasFDerivAt).unique hid)
  have hh := congrArg LinearMap.det hl
  rw [LinearMap.det_comp,LinearMap.det_id] at hh
  intro hz
  rw [show LinearMap.det (fderiv ℝ e y).toLinearMap = 0 from hz,mul_zero] at hh
  exact zero_ne_one hh

include he hi in
theorem chart_abs_det_smooth : ContDiffOn ℝ ∞ (fun y ↦ |(fderiv ℝ e y).det|) e.source :=
  (chart_det_smooth (he.fderiv_of_isOpen e.open_source (by simp))).abs
    (fun _ hy ↦ chart_det_ne e he hi hy)

end ANNS.EllipticLocal
