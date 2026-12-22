module

public import ANNSUedaBridge.HermanSquare

/-! # ANNS III.3.11. Failure of the Diophantine condition for this itinerary. -/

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
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}
open ANNS.ChapterI
variable {v : ℕ → ℝ}

theorem Entries.sq_size (e : Entries θ squareEntries) (n : ℕ) :
    size θ n ≤ power n/2 := by
  induction n with
  | zero => norm_num [power,size,total_zero]
  | succ n ih =>
    rw [size_step e.irr,power]
    nlinarith [power_large n,(e.cost_sq n).2]

theorem Entries.sq_size_next (e : Entries θ squareEntries) (n : ℕ) :
    size θ (n+1) ≤ 2*power n := by
  rw [size_step e.irr]
  linarith [e.sq_size n,(e.cost_sq n).2,power_large n]

theorem Entries.sq_not_diophantine (e : Entries θ squareEntries) : ¬ Diophantine θ := by
  intro d
  obtain ⟨C,p,a⟩ := size_control d
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C)
  have t := ((e.cost_sq (n+1)).1.trans_le (a _)).trans_le
    (mul_le_mul_of_nonneg_left (e.sq_size_next n) (by linarith : 0 ≤ C))
  rw [power] at t
  linarith [mul_lt_mul_of_pos_right (by linarith [power_lower n] : 2*C < power n) (power_pos n)]

end Herman
end
end ANNS.ChapterIII.Dynamics
