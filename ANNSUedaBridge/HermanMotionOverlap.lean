module

public import ANNSUedaBridge.HermanMotionPeriod

/-! # ANNS III.3.11. One uniform formula for the inner and outer overlap. -/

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
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def crossBand (d : ℝ) (z : ℂ) := |z.im| < d-3 ∨ d+3 < |z.im|

theorem PeriodData.overlap (a : PeriodData A d r F J) (p : |z.re| < 1/16)
    (i : crossBand d z) : J (z+A) = edgeMove A d F (J z) + A := by
  have k := (abs_im_le_norm _).trans (a.chart.near z)
  rw [sub_im] at k
  rcases i with i|i
  · have t : |(J z).im| ≤ d := by linarith [abs_sub_abs_le_abs_sub (J z).im z.im]
    rw [a.inner p (by linarith),edgeMove_inner t,sub_add_cancel]
  have v := abs_sub_abs_le_abs_sub z.im (J z).im
  rw [abs_sub_comm] at v
  have w : d < |(J z).im| := by linarith
  rw [a.chart.high _ p (by linarith),edgeMove_outer w]

theorem PeriodData.overlap_unit (a : PeriodData A d r F J) (p : |z.re| < 1/16)
    (i : crossBand d z) : J (z+A)+1 = edgeMove A d F (J z+1) + A := by
  rw [a.overlap p i,a.control.local_period]
  abel
end Herman
end
end ANNS.ChapterIII.Dynamics
