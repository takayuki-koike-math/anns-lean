module

public import ANNSUedaBridge.HermanScalePerturbation

/-! # ANNS III.3.11. The bounded multiplier in the new coordinate. -/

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
def stepFactor (A d : ℝ) (F J : ℂ → ℂ) (w : ℂ) :=
  periodExp A (cylinderStep A d F J (discBack (markRadius A d) w))

theorem PeriodData.factor_reg (a : PeriodData A d r F J) (i : InAnnulus r w)
    (m : offMarks (markRadius A d) w) : AnalyticAt ℂ (stepFactor A d F J) w :=
  (periodExp_hol _ _).comp (f:=cylinderStep A d F J ∘ discBack (markRadius A d))
    ((a.valid_reg i m).comp (discBack_reg m))

theorem PeriodData.factor_scaled (a : PeriodData A d r F J) (w : ℂ) :
    A * ‖stepFactor A d F J w - periodExp A 1‖ ≤ 1/500 :=
  periodExp_close a.long (a.step_bound _)

theorem PeriodData.factor_near (a : PeriodData A d r F J) (w : ℂ) :
    ‖stepFactor A d F J w - periodExp A 1‖ ≤ 1/500 :=
  (le_mul_of_one_le_left (norm_nonneg _) a.long.le).trans (a.factor_scaled _)

theorem PeriodData.factor_change (a : PeriodData A d r F J) (w : ℂ) :
    A * ‖stepFactor A d F J w - 1‖ ≤ 20 := by
  apply (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (periodExp A 1) _) a.pos.le).trans
  rw [mul_add]
  linarith only [a.factor_scaled w,periodExp_one_le a.pos]
end Herman
end
end ANNS.ChapterIII.Dynamics
