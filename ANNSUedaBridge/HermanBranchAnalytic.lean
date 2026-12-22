module

public import ANNSUedaBridge.HermanBranchDescent

/-! # ANNS III.3.11. Analytic descent follows from the nonvanishing derivative of the covering. -/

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
theorem periodExp_hol (A : ℝ) (z : ℂ) : AnalyticAt ℂ (periodExp A) z :=
  (turn_hol _).comp (f:=fun w : ℂ => w/A) analyticAt_id.div_const

theorem periodExp_deriv (p : 0 < A) (z : ℂ) : deriv (periodExp A) z ≠ 0 := by
  have t := ((turn_hol (z/A)).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id' z).div_const (A:ℂ))).deriv
  exact ne_of_eq_of_ne t (mul_ne_zero (turn_deriv _)
    (div_ne_zero one_ne_zero (ofReal_ne_zero.mpr p.ne')))

theorem PeriodData.step_reg (a : PeriodData A d r F J) (i : z ∈ branchRegion A d) :
    AnalyticAt ℂ (cylinderStep A d F J) (periodExp A z) := by
  apply (analyticAt_comp_iff_of_deriv_ne_zero (periodExp_hol A z)
    (periodExp_deriv (zero_lt_one.trans a.long) _)).mp
  have y : AnalyticAt ℂ (unitAdvance A d F J) z := (a.advance_reg z i).sub analyticAt_id
  apply y.congr
  filter_upwards [(branchRegion_open A d).mem_nhds i] with w h
  exact (a.step_apply h).symm
end Herman
end
end ANNS.ChapterIII.Dynamics
