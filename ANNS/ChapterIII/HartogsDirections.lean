module

public import ANNS.ChapterIII.HartogsUniform

/-! # ANNS III.1.18. Uniform estimates in an arbitrary family of directions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical

variable {T : Type} [Nonempty T] {b : T → ℕ → ℂ → ℂ} {M A B L ρ r : ℝ}

/-- Apply the one-variable subharmonic argument to a sequence of potentially bad
directions. No compactness or topology on the direction set is required. -/
theorem uniform_directions (hr : ρ < r) (hB : 0 < B) (hA : 0 ≤ A) (hL : A < L)
    (hd : ∀ v n, DifferentiableOn ℂ (b v n) (ball 0 r))
    (hb : ∀ v n, ∀ z ∈ ball (0:ℂ) r, ‖b v n z‖ ≤ M * B^n)
    (hp : ∀ z ∈ ball (0:ℂ) r, ∃ C : ℝ, ∀ v n, ‖b v n z‖ ≤ C * A^n) :
    ∃ N : ℕ, ∀ k > N, ∀ v, ∀ z ∈ closedBall (0:ℂ) ρ, ‖b v k z‖ ≤ L^k := by
  let Good (k : ℕ) (v : T) := ∀ z ∈ closedBall (0:ℂ) ρ, ‖b v k z‖ ≤ L^k
  have choice (k : ℕ) : ∃ v : T, Good k v → ∀ u, Good k u := by
    by_cases h : ∀ u, Good k u
    · exact ⟨Classical.arbitrary _,fun _ ↦ h⟩
    obtain ⟨v,hv⟩ := not_forall.mp h
    exact ⟨v,fun hy ↦ (hv hy).elim⟩
  choose v hv using choice
  have h (z : ℂ) (hz : z ∈ ball 0 r) : ∃ C : ℝ, ∀ n, ‖b (v n) n z‖ ≤ C * A^n := by
    obtain ⟨C,hC⟩ := hp z hz
    exact ⟨C,fun n ↦ hC _ _⟩
  obtain ⟨N,hN⟩ := formula_111 (a := fun n ↦ b (v n) n) hr hB hA hL
    (fun n ↦ hd _ n) (fun n ↦ hb _ n) h
  exact ⟨N,fun k hk ↦ hv k (hN k hk)⟩

theorem uniform_series_bound (hr : ρ < r) (hB : 0 < B) (hA : 0 ≤ A) (hL : A < L)
    (hd : ∀ v n, DifferentiableOn ℂ (b v n) (ball 0 r))
    (hb : ∀ v n, ∀ z ∈ ball (0:ℂ) r, ‖b v n z‖ ≤ M * B^n)
    (hp : ∀ z ∈ ball (0:ℂ) r, ∃ C : ℝ, ∀ v n, ‖b v n z‖ ≤ C * A^n)
    {w : ℂ} (hw : L * ‖w‖ < 1) :
    ∃ C : ℝ, ∀ v, ∀ z ∈ ball (0:ℂ) ρ, ∀ y : ℂ,
      HasSum (fun k ↦ b v k z * w^k) y → ‖y‖ ≤ C := by
  obtain ⟨N,hN⟩ := uniform_directions hr hB hA hL hd hb hp
  let u (k : ℕ) := if k ≤ N then M * B^k * ‖w‖^k else (L * ‖w‖)^k
  have hs : Summable u := (summable_geometric_of_lt_one
    (mul_nonneg (hA.trans hL.le) (norm_nonneg _)) hw).congr_atTop (by
      filter_upwards [eventually_gt_atTop N] with k hk
      exact (ite_eq_right (not_le.mpr hk)).symm)
  refine ⟨∑' k, u k,fun v z hz y hy ↦ hy.norm_le_of_bounded hs.hasSum ?_⟩
  intro k
  rw [norm_mul,norm_pow]
  unfold u
  split
  · exact mul_le_mul_of_nonneg_right (hb v k z (ball_subset_ball hr.le hz)) (by positivity)
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hN k (by omega) v z (ball_subset_closedBall hz)) (by positivity)

end ANNS.ChapterIII.Hartogs
