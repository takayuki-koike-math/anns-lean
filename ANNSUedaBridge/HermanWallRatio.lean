module

public import ANNSUedaBridge.HermanWallPiece

/-! # ANNS III.3.11. Exact differential identity in the central strip. -/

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
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem Slopes.wall_ratio (p : Slopes N) (l : 1 ≤ A) (j : EdgeJet d 4 M F)
    (i : -1/12 < z.re) (a : z.re-A < 1/12) (w : |z.im| ≤ d) :
    valDz A F z * wallBar A d F z = valBar A F z * (1 + wallDz A d F z) := by
  have s := (abs_nonneg _).trans w
  have k := j.trim (show (3:ℝ) ≤ 4 by norm_num)
  have f : EdgeJet d 3 M (deriv F) := (j.trim (show (3:ℝ)+1 ≤ 4 by norm_num)).derivative
  rcases le_or_gt (z.re-A) (-1/2) with u|u
  · rw [wallBar,wall_left p.change k l s i u slopeCut_off,mul_zero,valBar,
      (cuts_off (show 2/5 < |z.re-A| by exact lt_abs.mpr (Or.inr (by linarith)))).1,
      zero_mul,zero_mul]
  rw [wallDz,Pi.add_apply,wallBar,wall_right p.change k l s u a,
    wall_right p.value f l s u a,weights_inside w,one_mul,one_mul,valDz,valBar]
  rcases valueCut_agrees (z.re-A) with e|e
  · simp only [e,zero_mul,mul_zero]
  rw [e]
  ring

theorem Slopes.wall_outside (p : Slopes N) (l : 1 ≤ A) (s : 0 ≤ d) (j : EdgeJet d 4 M F)
    (i : -1/12 < z.re) (a : z.re-A < 1/12)
    (w : d+1 ≤ |z.im| ∨ z.re-A ≤ -1/2) : wallBar A d F z = 0 := by
  have k := j.trim (show (3:ℝ) ≤ 4 by norm_num)
  rw [wallBar]
  rcases le_or_gt (z.re-A) (-1/2) with u|u
  · exact wall_left p.change k l s i u slopeCut_off
  rw [wall_right p.change k l s u a]
  simp [topWeight,botWeight,taper_off (w.resolve_right u.not_ge)]
end Herman
end
end ANNS.ChapterIII.Dynamics
