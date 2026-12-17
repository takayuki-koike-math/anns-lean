module

public import ANNS.ChapterIII.HartogsSubharmonic

/-! # ANNS III.1.18. Hartogs' lemma applied to a family of Taylor coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical
open ANNS.OneVariable Real InnerProductSpace
variable {f : ℂ → ℂ} {D : Set ℂ} {z : ℂ} {R r ρ M C : ℝ}

variable {a : ℕ → ℂ → ℂ} {A B L : ℝ}

theorem eventually_pow_le (C : ℝ) (hA : 0 ≤ A) (h : A < L) :
    ∀ᶠ n : ℕ in atTop, C * A^n ≤ L^n := by
  have hp := lt_of_le_of_lt hA h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hA hp.le)
    ((div_lt_one hp).mpr h)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [div_pow,← mul_div_assoc,div_lt_one (pow_pos hp _)] at hn
  exact hn.le

theorem uniform_log_bound (hB : 0 < B)
    (hb : ∀ n, ∀ z ∈ D, ‖a n z‖ ≤ M * B^n) (n : ℕ) (z : ℂ) (hz : z ∈ D) :
    scaledLog n (a (n+1)) z ≤ (Real.log (max 1 M * B) : WithBot ℝ) := by
  have hm : 1 ≤ max 1 M := le_max_left _ _
  rw [scaledLog_le_log n (mul_pos (zero_lt_one.trans_le hm) hB),mul_pow]
  refine (hb _ z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (le_max_right _ _).trans (le_self_pow₀ hm (by omega))

theorem log_limsup (hA : 0 ≤ A) (h : A < L)
    (hp : ∃ C : ℝ, ∀ n, ‖a n z‖ ≤ C * A^n) :
    limsup (fun n ↦ scaledLog n (a (n+1)) z) atTop ≤ (Real.log L : WithBot ℝ) := by
  obtain ⟨C,hC⟩ := hp
  refine limsup_le_of_le (h := ?_)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_pow_le C hA h)] with n hn
  exact (scaledLog_le_log n (hA.trans_lt h)).mpr ((hC _).trans hn)

/-- The constant multiplying A^n is allowed to depend on z. -/
theorem formula_111 (hr : ρ < r) (hB : 0 < B) (hA : 0 ≤ A) (hL : A < L)
    (hd : ∀ n, DifferentiableOn ℂ (a n) (ball 0 r))
    (hb : ∀ n, ∀ z ∈ ball (0:ℂ) r, ‖a n z‖ ≤ M * B^n)
    (hp : ∀ z ∈ ball (0:ℂ) r, ∃ C : ℝ, ∀ n, ‖a n z‖ ≤ C * A^n) :
    ∃ N : ℕ, ∀ k > N, ∀ z ∈ closedBall (0:ℂ) ρ, ‖a k z‖ ≤ L^k := by
  obtain ⟨b,hAb,hbL⟩ := exists_between hL
  obtain ⟨s,hρ,hs⟩ := exists_between hr
  obtain ⟨N,_,hN⟩ := mini_exercise_9_7_ii
    (fun k ↦ scaledLog_subharmonic k isOpen_ball (hd (k+1))) hρ hs
    (fun k z hz ↦ uniform_log_bound hB hb k z (ball_subset_ball hs.le hz))
    (fun z hz ↦ log_limsup (a := a) hA hAb (hp z hz))
    (Real.log_lt_log (hA.trans_lt hAb) hbL)
  refine ⟨N+1,?_⟩
  rintro (_|k) hk z hz
  · omega
  exact (scaledLog_le_log k (hA.trans_lt hL)).mp (hN k (by omega) z hz)

end ANNS.ChapterIII.Hartogs
