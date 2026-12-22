module

public import ANNSUedaBridge.BrjunoLinearization
public import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
public import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
public import Mathlib.Algebra.ContinuedFractions.Determinant

/-! # ANNS III.3.11–12. Denominators of convergents in (255). -/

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

namespace Brjuno
open GenContFract Schroeder SmallCycles
variable {θ : ℝ} {k n m i j N : ℕ}

/-- The ordinary continued fraction of the angle, using mathlib's indexing
with denominator q₀ = 1. -/
def denoms (θ : ℝ) : ℕ → ℝ := (GenContFract.of θ).dens

theorem den_zero (θ : ℝ) : denoms θ 0 = 1 := zeroth_den_eq_one

theorem den_mono (θ : ℝ) : Monotone (denoms θ) :=
  monotone_nat_of_le_succ fun _ => of_den_mono

theorem den_one (θ : ℝ) (n : ℕ) : 1 ≤ denoms θ n := by
  rw [← den_zero θ]
  exact den_mono θ (Nat.zero_le n)

theorem den_pos (θ : ℝ) (n : ℕ) : 0 < denoms θ n := zero_lt_one.trans_le (den_one θ n)

theorem infinite (h : Irrational θ) (n : ℕ) : ¬ (GenContFract.of θ).TerminatedAt n := by
  intro t
  obtain ⟨q,v⟩ := exists_rat_eq_of_terminates ⟨n,t⟩
  exact h.ne_rat q v

theorem fib_lower (h : Irrational θ) (n : ℕ) :
    (Nat.fib (n+1):ℝ) ≤ denoms θ n :=
  succ_nth_fib_le_of_nth_den (.inr (infinite h _))

theorem linear_fib (n : ℕ) : n ≤ Nat.fib (n+1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have hp := Nat.fib_pos.mpr (Nat.succ_pos n)
      rw [Nat.fib_add_two]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Nat.lt_add_of_pos_left hp))

theorem den_unbounded (h : Irrational θ) (n : ℕ) : ∃ N : ℕ, 2 * (n:ℝ) ≤ denoms θ N := by
  refine ⟨2*n,le_trans ?_ (fib_lower h (2*n))⟩
  exact_mod_cast linear_fib (2*n)

end Brjuno
end
end ANNS.ChapterIII.Dynamics
