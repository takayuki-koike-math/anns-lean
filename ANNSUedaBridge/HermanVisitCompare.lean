module

public import ANNSUedaBridge.HermanVisitCatch

/-! # ANNS III.3.11. A gap of four and enough preliminary steps suffice to catch the Brjuno function. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
theorem no_visits_bound (h : Irrational θ) (p : ¬ Visits θ x) :
    ∃ n, phi (alpha θ n) ≤ scan θ x n + 4 := by
  obtain ⟨n,u⟩ := no_visits h p
  have l := u.bound (irrational h n) 0
  rw [phi_zero (irrational h n),scan] at l
  exact ⟨n,l⟩

theorem comparison (h : Irrational θ) (q : 0 ≤ x) (p : x+4 ≤ (k:ℝ))
    (m i : ℕ) : scan (alpha θ (m+k)) x i + 4 ≤ height (alpha θ m) (k+i) := by
  have z := height_ge (irrational h m) k
  rw [← scan_zero] at z
  have g := scan_gap (irrational h (m+k)) q (show x ≤ scan (alpha θ m) 0 k by linarith) i
  rw [scan_later h] at g
  rw [← scan_zero]
  linarith

theorem catch_after (h : Irrational θ) (q : 0 ≤ x) (p : x+4 ≤ (k:ℝ))
    (v : ¬ Visits (alpha θ (m+k)) x) :
    ∃ i : ℕ, phi (alpha θ (m+i)) ≤ height (alpha θ m) i := by
  obtain ⟨i,t⟩ := no_visits_bound (irrational h _) v
  rw [shift h,Nat.add_assoc] at t
  exact ⟨k+i,t.trans (comparison h q p m i)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
