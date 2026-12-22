module

public import ANNSUedaBridge.HermanPhysicalCrossing

/-! # ANNS III.3.11. The final step crossing the right seam. -/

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
theorem PeriodData.physical_turn (a : PeriodData A d r F J)
    (i : withinUnit z) (h : z ∈ band 2) (u : F z ∈ band 2) (j : 1 ≤ (F z).re) :
    quotientLift A d F J (physicalAngle A d J (F z-1)) = physicalAngle A d J z + 1 := by
  have t := a.end_interval i h j
  have c := a.physical_crossing i h u j
  have v := (a.window_inverse t (unit_sub_band u)).2
  have k : edgeMove A d F (J (invFun J z)) = J (invFun J (F z-1))+1-A := by
    have b : |z.im| ≤ d := (show |z.im| ≤ 2 from h).trans (by linarith [a.tall])
    rw [a.window_back (small_window (a.unit_interval i) h),edgeMove_inner b,
      a.window_back (small_window t (unit_sub_band u)),sub_add_cancel]
  rw [physicalAngle,a.angle_update (Or.inr c) v,a.advance_cross c,a.crossing_eq_of c k,
    angle_period a.pos,physicalAngle]
end Herman
end
end ANNS.ChapterIII.Dynamics
