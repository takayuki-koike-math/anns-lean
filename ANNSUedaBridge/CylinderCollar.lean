module

public import ANNSUedaBridge.CylinderInterpolation

/-! # ANNS III.3.12. A single tolerance for every circumference. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open scoped ContDiff
open Complex


variable {P : ℂ ≃ₜ ℂ}

/-- A universal tolerance for changing the complex structure in the collar.
The input is a holomorphic perturbation, the output is uniform for A ≥ 1. -/
theorem seam_tolerance (ht : 0 < t) : ∃ b : ℝ, 0 < b ∧ 27*b ≤ t ∧ ∀ A : ℝ, 1 ≤ A →
    ∀ F : ℂ → ℂ, Decay b 3 F → ∃ M : ℝ, Seams A M F ∧ 8*(32*M) ≤ t ∧
    ∃ P, Straightens A (32*M) (numerator A F) (denominator A F) P := by
  obtain ⟨N,p,q⟩ := cut_bounds
  have hn := p.pos
  let b := min (t/27) (min t (1/2)/(8*32*4*N*27))
  have hb : 0 < b := by unfold b; positivity
  have h : 8*(32*(4*N*(27*b))) ≤ min t (1/2) := by
    have h' := (le_div_iff₀ (by positivity : 0 < 8*32*4*N*27)).mp
        (show b ≤ min t (1/2)/(8*32*4*N*27) from min_le_right _ _)
    convert h' using 1
    ring
  refine ⟨b,hb,by linarith only [show b ≤ t/27 from min_le_left _ _],fun A ha F d => ?_⟩
  have j := d.jets hb.le
  have e : Seams A (4*N*(27*b)) F :=
    ⟨ha,p.localize j.nonneg j.value j.first j.second,q.localize j.nonneg j.first j.second j.third⟩
  exact ⟨_,e,h.trans (min_le_left _ _),straighten_cylinder (zero_lt_one.trans_le ha)
    e.sources.1 e.sources.2 (by linarith only [h.trans (min_le_right _ _)])⟩

theorem Seams.regular (d : Seams A M F) (h : Decay N 0 F)
    (p : Straightens A (32*M) (numerator A F) (denominator A F) P)
    (hl : -1/12 < (P.symm z).re) (hr : (P.symm z).re-A < 1/12)
    (ht : 1 < (P.symm z).im ∨ (P.symm z).im < 0 ∨ (P.symm z).re-A < -1/2) :
    DifferentiableAt ℂ (interpolate A F ∘ P.symm) z := by
  rcases ht with hy | hu
  · apply p.pullback z _ (valDz A F (P.symm z)) (valBar A F (P.symm z)) _
      (d.ratio hl hr hy.le)
    refine (blend_derivative (h.reg _ (by simpa using (zero_le_one.trans hy.le)))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds (zero_lt_one.trans hy))]
      with w hw
    exact ite_eq_left hw
  apply p.pullback z _ 1 0
  · have hi : HasFDerivAt id (jac 1 0) (P.symm z) := by
      refine (hasFDerivAt_id _).congr_fderiv ?_
      ext1 x
      simp [jac_apply]
    apply hi.congr_of_eventuallyEq
    rcases hu with hy | hx
    · filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hy)] with w hw
      exact ite_eq_right (not_lt.mpr hw.le)
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds
      (show (P.symm z).re < A-1/2 by linarith))] with w hw
    exact interpolate_away (z := w) (by linarith) F
  rw [one_mul,zero_mul]
  exact hu.elim (fun hy => d.bottom hl hr hy.le) (fun hx => d.left hl hx.le)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
