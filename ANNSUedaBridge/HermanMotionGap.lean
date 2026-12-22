module

public import ANNSUedaBridge.HermanMotionSpace

/-! # ANNS III.3.11. Bound the exponential of the excess by the smaller of period and height. -/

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
theorem Room.log_gap (p : Room (stepFloor M) A r s) :
    2 * Real.pi * (r+20-(s-edgeLoss M)/A) ≤ Real.log (min A s) - 200000000 := by
  have j : 0 ≤ Real.log (min A s) :=
    Real.log_nonneg (le_min p.period.le (by linarith [stepFloor_large M,p.input]))
  have g : edgeLoss M/A ≤ edgeLoss M :=
    div_le_self (by linarith [edgeLoss_lower M]) p.period.le
  have h : r + 20 - (s-edgeLoss M)/A ≤ Real.log (min A s)/1000 - 1000000000 := by
    rw [sub_div]
    have e := p.margin
    unfold stepFloor at e
    linarith [edgeLoss_lower M]
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Real.pi by positivity)).trans
  nlinarith only [Real.pi_gt_three,Real.pi_lt_four,j,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le j]

theorem Room.space (p : Room (stepFloor M) A r s) : Spacious A (s-edgeLoss M) r := by
  have t := p.period
  have n : 0 < min A s := lt_min (by linarith) (by linarith [stepFloor_large M,p.input])
  refine ⟨t,height_tall p.input,by linarith [stepFloor_large M,p.output],?_⟩
  have k := Real.exp_le_exp.mpr p.log_gap
  rw [Real.exp_sub,Real.exp_log n,le_div_iff₀ (Real.exp_pos _)] at k
  have u := Real.add_one_le_exp 200000000
  have w := mul_le_mul_of_nonneg_left u
    (Real.exp_pos (2*Real.pi*(r+20-(s-edgeLoss M)/A))).le
  linarith only [w,k,minimum_cost p.input (show 0 ≤ A by linarith),
    Real.exp_pos (2*Real.pi*(r+20-(s-edgeLoss M)/A))]
end Herman
end
end ANNS.ChapterIII.Dynamics
