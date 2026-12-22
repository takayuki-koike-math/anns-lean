module

public import ANNSUedaBridge.BrjunoSufficiency

/-! # ANNS III.3.11. Matching the Newton scales with continued-fraction denominators. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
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

/-- The logarithmic size of the correction at step i. -/
def level (i : ℕ) := (3/2:ℝ)^i

theorem level_one (i : ℕ) : 1 ≤ level i := one_le_pow₀ (by norm_num)
theorem level_pos (i : ℕ) : 0 < level i := zero_lt_one.trans_le (level_one _)
theorem level_succ (i : ℕ) : level (i+1) = level i * (3/2) := pow_succ _ _

theorem threshold (h : Irrational θ) (i : ℕ) :
    ∃ n, level i < Real.log (denoms θ (n+1)) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (Real.exp (level i))
  obtain ⟨n,hn⟩ := den_unbounded h j
  refine ⟨n,(Real.lt_log_iff_exp_lt (den_pos _ _)).mpr ?_⟩
  exact hj.trans_le ((show (j:ℝ) ≤ denoms θ n by linarith [Nat.cast_nonneg (α:=ℝ) j]).trans
    (den_mono _ (Nat.le_succ _)))

/-- Take the last denominator not exceeding exp(level i). -/
def slot (θ : ℝ) (i : ℕ) := if h : Irrational θ then Nat.find (threshold h i) else 0

theorem above (h : Irrational θ) (i : ℕ) :
    level i < Real.log (denoms θ (slot θ i + 1)) := by
  rw [slot,dite_eq_left h]
  exact Nat.find_spec (threshold h i)

def cutoff (θ : ℝ) (i : ℕ) := denoms θ (slot θ i)
theorem cutoff_one (θ : ℝ) (i : ℕ) : 1 ≤ cutoff θ i := den_one _ _
theorem cutoff_pos (θ : ℝ) (i : ℕ) : 0 < cutoff θ i := den_pos _ _

theorem cutoff_upper (h : Irrational θ) (i : ℕ) : cutoff θ i ≤ Real.exp (level i) := by
  unfold cutoff
  rw [← Real.log_le_iff_le_exp (den_pos _ _)]
  cases e : slot θ i with
  | zero => rw [den_zero,Real.log_one]; exact (level_pos _).le
  | succ n =>
    rw [slot,dite_eq_left h] at e
    exact le_of_not_gt (Nat.find_min (threshold h i) (by omega : n < Nat.find (threshold h i)))

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
