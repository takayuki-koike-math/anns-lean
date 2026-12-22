module

public import ANNSUedaBridge.CylinderCut

/-! # ANNS III.3.12. Absolute bounds on both seam profiles. -/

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


theorem cut_bounds : ∃ M, Profile M slopeCut ∧ Profile M valueCut := by
  have hs : ContDiff ℝ ∞ slopeCut := by
    exact (ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.mp rise_smooth).2).div_const _
  have ht : ContDiff ℝ ∞ valueCut := by
    have h := ofRealCLM.contDiff.comp rise_smooth
    exact h.mul (contDiff_const.sub (h.comp (contDiff_id.sub contDiff_const)))
  have hx (x : ℝ) (h : 1/2 ≤ |x|) :
      ∀ᶠ y in 𝓝 x, slopeCut y = 0 ∧ valueCut y = 0 :=
    (continuous_abs.continuousAt.eventually
      (lt_mem_nhds (show 2/5 < |x| by linarith))).mono fun _ t => cuts_off t
  obtain ⟨M,e⟩ := exists_profile hs (fun x h => (hx x h).mono fun _ t => t.1)
  obtain ⟨N,d⟩ := exists_profile ht (fun x h => (hx x h).mono fun _ t => t.2)
  have mono {f : ℝ → ℂ} {a b : ℝ} (p : Profile a f) (h : a ≤ b) : Profile b f :=
    ⟨p.pos.trans_le h,p.smooth,p.off,fun x => (p.value x).trans h,
      fun x => (p.first x).trans h,fun x => (p.second x).trans h⟩
  exact ⟨max M N,mono e (le_max_left _ _),mono d (le_max_right _ _)⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
