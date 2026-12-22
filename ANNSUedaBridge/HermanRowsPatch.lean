module

public import ANNSUedaBridge.HermanRowsBounds

/-! # ANNS III.3.11. Joint continuity and uniform row bounds. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
theorem row_cont (s : 10 ≤ H) (p : Profile N f) (d : DiskJet (H-1) M F) :
    Continuous (uncurry (rowCut H f F)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rcases lt_or_ge |a.2| (1/2) with l|l
  · have u : Continuous (fun t : ℝ × ℝ => Renormalization.point (cropHeight H t.1) t.2) := by
      have j := crop_cont H
      unfold Renormalization.point
      fun_prop
    have b : ‖Renormalization.point (cropHeight H a.1) a.2‖ ≤ H-1 := by
      linarith [disc_row (H:=H) (y:=cropHeight H a.1) (by linarith [crop_bound s a.1]) l]
    exact (p.smooth.continuous.comp continuous_snd).continuousAt.mul
      ((continuous_ofReal.comp (attenuate_cont.comp continuous_fst)).continuousAt.mul
        ((d.reg _ b).continuousAt.comp (f:=fun t : ℝ × ℝ => Renormalization.point (cropHeight H t.1) t.2) u.continuousAt))
  apply (continuousAt_const (y:=(0:ℂ))).congr
  filter_upwards [continuous_snd.continuousAt.eventually (p.off a.2 l)] with t h
  simp only [uncurry,rowCut,h,Pi.zero_apply,zero_mul]

theorem row_patch (s : 10 ≤ H) (p : Profile N f) (d : DiskJet (H-1) M F) :
    Patch (4*N*(Real.exp 1*M)) (rowCut H f F) := by
  have n := p.pos
  have m := d.nonneg
  exact ⟨by positivity,row_cont s p d,row_window s p d⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
