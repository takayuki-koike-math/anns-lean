module

public import ANNSUedaBridge.HermanAxisChange

/-! # ANNS III.3.11. Recovery of the angular parameter from a point of the physical interval. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem PeriodData.axis_range (a : PeriodData A d r F J) (i : t ∈ Icc (0:ℝ) 1) :
    axisInterval A J t ∈ Icc (-1/1000) (A+1/1000) := by
  have b := abs_le.mp ((abs_re_le_norm _).trans (a.chart.near (↑(t*A):ℂ)))
  rw [sub_re,ofReal_re] at b
  have v := a.interval_bounds i
  unfold axisInterval
  exact ⟨by linarith,by linarith⟩

theorem PeriodData.axis_recover (a : PeriodData A d r F J) (i : t ∈ Icc (0:ℝ) 1) :
    physicalAngle A d J (axisInterval A J t) = ↑(axisInterval A (discAngle A d) t) := by
  have h : (↑(t*A):ℂ) ∈ centralWindow A :=
    small_window (A:=A) (by
      rw [ofReal_re]
      have v := a.interval_bounds i
      exact ⟨by linarith,by linarith⟩) (real_mem (by norm_num) _)
  have u := (a.chart.buffer (a.window_interior h)).undo
    (w:=↑(t*A)) (by rw [dist_eq_norm]; exact (a.chart.near _).trans_lt (by norm_num))
  rw [axisInterval,physicalAngle,a.chart.real,u,axisInterval]
  exact Complex.ext (by rw [ofReal_re]) (by rw [ofReal_im,a.angle_im])
end Herman
end
end ANNS.ChapterIII.Dynamics
