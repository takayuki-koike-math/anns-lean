module

public import ANNSUedaBridge.QuadraticObstruction

/-! # ANNS III.3.12. An upper bound for the small divisor at every convergent. -/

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
open Schroeder SmallCycles
variable {θ : ℝ} {k n m i j N : ℕ}

/-- Converting the real-valued denominator of mathlib into a positive natural number. -/
def index (θ : ℝ) (n : ℕ) : ℕ := ⌊denoms θ n⌋₊

theorem index_cast (h : Irrational θ) (n : ℕ) : (index θ n:ℝ) = denoms θ n := by
  obtain ⟨_,q,_,he⟩ := integral h n
  have hv : 0 < (q:ℝ) := he ▸ den_pos θ n
  have hqi : 0 < q := by exact_mod_cast hv
  have ht : (q.toNat : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hqi.le
  rw [index,he,← ht,Nat.floor_natCast]

theorem index_pos (h : Irrational θ) (n : ℕ) : 0 < index θ n := by
  have t := den_pos θ n
  rw [← index_cast h n] at t
  exact_mod_cast t

theorem return_upper (h : Irrational θ) (n : ℕ) :
    gap (rot θ) (index θ n) ≤ 2 * Real.pi / denoms θ (n+1) := by
  obtain ⟨p,_,hp,_⟩ := integral h n
  rw [gap_angle θ _ p,index_cast h n,← hp]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_of_pos Real.pi_pos,← mul_assoc]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (return_bound h n)
    (by positivity : (0:ℝ) ≤ 2 * Real.pi)

end Brjuno
end
end ANNS.ChapterIII.Dynamics
