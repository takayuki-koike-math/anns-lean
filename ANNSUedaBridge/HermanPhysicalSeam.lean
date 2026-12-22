module

public import ANNSUedaBridge.HermanPhysicalDomain

/-! # ANNS III.3.11. A direct crossing of the seam with no intervening unit step. -/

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
theorem PeriodData.window_undo (a : PeriodData A d r F J) (i : J z ∈ centralWindow A) :
    invFun J (J z) = z :=
  (a.chart.buffer (a.window_interior i)).undo (by simp)

theorem PeriodData.physical_seam (a : PeriodData A d r F J)
    (i : withinUnit z) (h : z ∈ band 2) (u : F z ∈ band 2) (j : (F z).re < 1) :
    physicalAngle A d J (F z) = physicalAngle A d J z + 1 := by
  have c := small_window (a.unit_interval i) h
  have q := abs_le.mp (a.physical_re h)
  have b : withinUnit (F z) := ⟨by linarith [a.long,i.1],j⟩
  have v : |(invFun J z).im| ≤ 3 := (a.window_inverse (a.unit_interval i) h).2
  have g : |(invFun J z).re| < 1/16 := by
    have l := abs_le.mp (a.window_horizontal c)
    exact abs_lt.mpr ⟨by linarith [i.1],by linarith [a.long]⟩
  have e := a.inner g (by linarith [a.tall])
  rw [a.window_back c] at e
  have r := small_window (a.unit_interval b) u
  rw [← e] at r
  rw [physicalAngle,← e,a.window_undo r,angle_period a.pos,physicalAngle]
end Herman
end
end ANNS.ChapterIII.Dynamics
