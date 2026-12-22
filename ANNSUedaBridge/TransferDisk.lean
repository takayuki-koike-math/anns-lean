module

public import ANNSUedaBridge.TransferMotion

/-! # ANNS III.3.12. Disks with at most one critical point. -/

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
namespace Transfer
variable {r R δ s : ℝ} {a b c z w : ℂ} {f g : ℂ → ℂ} {n m : ℕ}

/-- The exact data used below. Neither the degree of the map nor a
straightening of its restriction is an assumption. -/
structure Disk (f : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  analytic : AnalyticOnNhd ℂ f (closedBall 0 R)
  zero : f 0 = 0
  boundary : ∀ z : ℂ, ‖z‖ = R → R < ‖f z‖
  unique : ∀ z ∈ ball 0 R, ∀ w ∈ ball 0 R, deriv f z = 0 → deriv f w = 0 → z = w

/-- The first n points, not including the endpoint, lie in the disk. -/
def Inside (f : ℂ → ℂ) (R : ℝ) (z : ℂ) (n : ℕ) : Prop :=
  ∀ i < n, f^[i] z ∈ ball 0 R

theorem Inside.start (t : Inside f R z (n+1)) : z ∈ ball 0 R := t 0 n.succ_pos
theorem Inside.tail (t : Inside f R z (n+1)) : Inside f R (f z) n :=
  fun i hi => t (i+1) (Nat.succ_lt_succ hi)
theorem Inside.cons (t : Inside f R (f z) n) (h : z ∈ ball 0 R) : Inside f R z (n+1) := by
  rintro (_ | i) hi
  · exact h
  · exact t i (Nat.lt_of_succ_lt_succ hi)
theorem Inside.snoc (t : Inside f R z n) (h : f^[n] z ∈ ball 0 R) : Inside f R z (n+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h'|rfl
  · exact t i h'
  · exact h
theorem Inside.restrict (t : Inside f R z n) (h : m ≤ n) : Inside f R z m :=
  fun i hi => t i (hi.trans_le h)

namespace Disk
theorem center (d : Disk f R) : 0 ∈ ball (0 : ℂ) R := mem_ball_self d.pos
theorem germ (d : Disk f R) : AnalyticAt ℂ f 0 := d.analytic 0 (ball_subset_closedBall d.center)
theorem inverse_mem (d : Disk f R) (hz : z ∈ closedBall 0 R) (h : f z ∈ closedBall 0 R) :
    z ∈ ball 0 R :=
  mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).lt_of_ne fun e =>
    (d.boundary z e).not_ge (mem_closedBall_zero_iff.mp h))

theorem away (d : Disk f R) (hne : f^[n] c ≠ 0) :
    ∃ δ, 0 < δ ∧ δ ≤ R ∧ ∀ i ≤ n, f^[i] c ∉ ball 0 δ := by
  induction n with
  | zero =>
    refine ⟨min R ‖c‖,lt_min d.pos (norm_pos_iff.mpr hne),min_le_left _ _,?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact fun h => (min_le_right _ _).not_gt (mem_ball_zero_iff.mp h)
  | succ n ih =>
    have hn : f^[n] c ≠ 0 := by
      intro h
      apply hne
      rw [iterate_succ_apply',h,d.zero]
    obtain ⟨r,hr,hrR,ha⟩ := ih hn
    refine ⟨min r ‖f^[n+1] c‖,lt_min hr (norm_pos_iff.mpr hne),(min_le_left _ _).trans hrR,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hi|rfl
    · exact fun h => ha i (Nat.lt_succ_iff.mp hi) (ball_subset_ball (min_le_left _ _) h)
    · exact fun h => (min_le_right _ _).not_gt (mem_ball_zero_iff.mp h)
end Disk

end Transfer
end
end ANNS.ChapterIII.Dynamics
