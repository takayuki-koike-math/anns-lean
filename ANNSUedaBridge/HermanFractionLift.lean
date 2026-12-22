module

public import ANNSUedaBridge.HermanFractionLog

/-! # ANNS III.3.11. The analytic lift with the prescribed branch of the angular logarithm. -/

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
def quotientLift (A d : ℝ) (F J : ℂ → ℂ) (z : ℂ) :=
  z+(A⁻¹:ℝ)+angleLog (unitRatio A d F J z)

theorem PeriodData.lift_reg (a : PeriodData A d r F J) (i : z ∈ strip (r+3)) :
    AnalyticAt ℂ (quotientLift A d F J) z := by
  have v := a.unitRatio_near (show |z.im| < r+3 from i).le
  have k := analyticAt_clog (log_domain (v.trans (by norm_num)))
  exact (analyticAt_id.add analyticAt_const).add (k.comp (a.unitRatio_reg i)).div_const

theorem PeriodData.lift_near (a : PeriodData A d r F J) (i : z ∈ band (r+3)) :
    ‖quotientLift A d F J z - (z+(A⁻¹:ℝ))‖ ≤ 1/100 := by
  rw [quotientLift,add_sub_cancel_left]
  exact angleLog_small (a.unitRatio_near i)

theorem quotientLift_period (A d : ℝ) (F J : ℂ → ℂ) (z : ℂ) :
    quotientLift A d F J (z+1) = quotientLift A d F J z + 1 := by
  have u := unitRatio_integer A d F J 1 z
  rw [Int.cast_one] at u
  rw [quotientLift,quotientLift,u]
  abel
end Herman
end
end ANNS.ChapterIII.Dynamics
