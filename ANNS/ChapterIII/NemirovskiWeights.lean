module

public import ANNS.ChapterIII.NemirovskiTransition

/-! # ANNS III.2.191. The cutoff weights are eventually fixed at each interior level. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Filter Function
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {ψ g : X → ℝ} {x y : X} {a b t : ℝ}
variable {V W U K M : Set X}
open Real (smoothTransition)
open MeasureTheory
variable {s r C : ℝ} {n : ℕ}

theorem transition_diff (t : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition t) t :=
  (transition_smooth.differentiable (by simp) t).hasDerivAt

theorem lower_deriv (a t : ℝ) :
    deriv (lower a) t = smoothTransition (t + a) +
      (t + a) * deriv smoothTransition (t + a) := by
  have h := (hasDerivAt_id' t).add_const a
  have d := (h.mul ((transition_diff (t+a)).comp t h)).deriv
  rw [one_mul,mul_one] at d
  exact d

theorem lower_pos (p : -a < t) : 0 < lower a t ∧ 0 < deriv (lower a) t := by
  have h : 0 < t+a := by linarith
  have l := Real.smoothTransition.pos_of_pos h
  rw [lower_deriv]
  exact ⟨mul_pos h l,add_pos_of_pos_of_nonneg l
    (mul_nonneg h.le Real.smoothTransition.monotone.deriv_nonneg)⟩

theorem upper_deriv (n : ℕ) (t : ℝ) :
    deriv (upper n) t = deriv smoothTransition (-(n:ℝ) * t) * -(n:ℝ) := by
  have h := (hasDerivAt_id' t).const_mul (-(n:ℝ))
  have d := ((transition_diff (-(n:ℝ) * t)).comp t h).deriv
  rw [mul_one] at d
  exact d

theorem upper_abs (n : ℕ) (t : ℝ) : |upper n t| ≤ 1 :=
  (abs_of_nonneg (Real.smoothTransition.nonneg _)).le.trans (Real.smoothTransition.le_one _)

theorem upper_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ), |deriv (upper n) t * t| ≤ C := by
  obtain ⟨C,p,h⟩ := transition_bound
  refine ⟨C,p,fun n t => ?_⟩
  rw [upper_deriv,mul_assoc,mul_comm]
  exact h _

theorem weight_deriv (a : ℝ) (n : ℕ) (t : ℝ) :
    deriv (weight a n) t = deriv (lower a) t * upper n t +
      lower a t * deriv (upper n) t :=
  (((lower_smooth a).differentiable (by simp) t).hasDerivAt.mul
    ((upper_smooth n).differentiable (by simp) t).hasDerivAt).deriv

theorem weight_off (h : t ∉ Ioo (-a) 0) (n : ℕ) : weight a n t = 0 := by
  by_cases p : -a < t
  · have e : 0 ≤ t := le_of_not_gt fun v => h ⟨p,v⟩
    rw [weight,upper,Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) e),mul_zero]
  rw [weight,lower,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero,zero_mul]

theorem weight_stable (a : ℝ) (ht : t < 0) :
    ∀ᶠ n : ℕ in atTop, weight a n t = lower a t ∧
      deriv (weight a n) t = deriv (lower a) t := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(-t)))] with n hn
  have h : 1 ≤ -(n:ℝ) * t := by
    rw [neg_mul,← mul_neg]
    exact (div_le_iff₀ (neg_pos.mpr ht)).mp hn
  have u : upper n t = 1 := Real.smoothTransition.one_of_one_le h
  rw [weight_deriv,upper_deriv,transition_right h,weight,u,mul_one,mul_one,
    zero_mul,mul_zero,add_zero]
  exact ⟨rfl,rfl⟩

end ANNS.ChapterIII.Nemirovski
