module

public import ANNSUedaBridge.HermanRowsSources
public import ANNSUedaBridge.CylinderRatio

/-! # ANNS III.3.11. The differential relation on the full frame. -/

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
theorem Slopes.ratio (p : Slopes N) (s : 10 ≤ H) (d : DiskJet H M F)
    (l : -1/12 < z.re) (v : z.re-1 < 1/12) (w : |z.im| ≤ H-10) :
    valDz 1 F z * barSeries H F (compress H z) =
      valBar 1 F z * (1 + dzSeries H F (compress H z)) := by
  have j := d.smaller (show H-1 ≤ H by linarith)
  rcases le_or_gt (z.re-1) (-1/2) with u|u
  · rw [barSeries,row_left s p.change j l u slopeCut_off,mul_zero,valBar,
      (cuts_off (show 2/5 < |z.re-1| by exact lt_abs.mpr (Or.inr (by linarith)))).1,
      zero_mul,zero_mul]
  rw [dzSeries,Pi.add_apply,barSeries,row_right s p.change j u v w,
    row_right s p.value d.derivative u v w,valDz,valBar,ofReal_one]
  rcases valueCut_agrees (z.re-1) with e|e
  · simp only [e,zero_mul,mul_zero]
  rw [e]
  ring

theorem frame_ball (h : z ∈ frame r) : ‖z-1‖ < r+100 := by
  have j := norm_le_abs_re_add_abs_im (z-1)
  simp only [sub_re,one_re,sub_im,one_im,sub_zero] at j
  have p : |z.re-1| < 2 := abs_lt.mpr (by constructor <;> linarith [h.1,h.2.1])
  linarith [h.2.2]
end Herman
end
end ANNS.ChapterIII.Dynamics
