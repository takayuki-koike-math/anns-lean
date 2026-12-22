module

public import ANNSUedaBridge.HermanTotalWidth
public import ANNSUedaBridge.CircleBrjunoWeight

/-! # ANNS III.3.11. An angle-independent summable allowance for the derivative. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

/-- The derivative loss at step i is controlled separately from the
width loss. This permits early steps with debit larger than one. -/
def slopeCost (i : ℕ) : ℝ := 1/16 * (1/2)^i
def slopeUsed (i : ℕ) : ℝ := 1/8 - 1/8 * (1/2)^i

theorem slope_zero : slopeUsed 0 = 0 := by norm_num [slopeUsed]

theorem slope_next (i : ℕ) : slopeUsed i + slopeCost i = slopeUsed (i+1) := by
  unfold slopeUsed slopeCost
  rw [pow_succ]
  ring

theorem slope_max (i : ℕ) : slopeUsed i ≤ 1/8 :=
  sub_le_self _ (by positivity)

theorem slope_estimate (i : ℕ) : wt (level i) 57 ≤ slopeCost i := by
  induction i with
  | zero =>
    norm_num [wt,level,slopeCost,Real.exp_neg]
    have e : 16 ≤ Real.exp 57 := by linarith [Real.add_one_le_exp 57]
    simpa [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 16) e
  | succ i ih =>
    rw [level_succ,show wt (level i * (3/2)) 57 = wt (level i) (57*(3/2)) by
      unfold wt; congr 1; ring]
    have t := wt_double (level_one i) (by norm_num : (57:ℝ)+1 ≤ 57*(3/2))
    unfold slopeCost at ih ⊢
    rw [pow_succ]
    linarith

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
