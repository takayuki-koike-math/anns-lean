module

public import ANNSUedaBridge.HermanQuotientStart

/-! # ANNS III.3.11. The required corrections keep the image in the chart. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem ReturnPair.control (q : ReturnPair P Q F G (r+100) b d) (e : d ≤ 1/100000)
    (a : PeriodChart P F B r) (i : x ∈ Icc (-1:ℝ) 0) (p : w ∈ box x r) (l : k ≤ 2) :
    AnalyticAt ℂ (crossing P F G B k) w ∧
      ‖crossing P F G B k w - predicted b k w‖ ≤ (2+k)/10000 := by
  induction k with
  | zero => simpa using q.crossing_start e a i p
  | succ k ih =>
    have u := Nat.le_of_succ_le l
    obtain ⟨j,m⟩ := ih u
    have o : (k:ℝ) ≤ 2 := by exact_mod_cast u
    have h := predicted_bound q.shift i p u
    have v : ‖crossing P F G B k w‖ ≤ r+100 := by
      linarith [norm_le_norm_sub_add (crossing P F G B k w) (predicted b k w)]
    refine ⟨?_,?_⟩
    · rw [show crossing P F G B (k+1) = scaled P F ∘ crossing P F G B k from
        funext fun t => crossing_succ P F G B k t]
      exact (q.first_hol v).comp j
    rw [crossing_succ,predicted_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (crossing P F G B k w+1) _).trans
    rw [add_sub_add_right_eq_sub,Nat.cast_succ]
    have h₁ := q.first.bound _ v
    unfold discrepancy at h₁
    linarith

theorem ReturnPair.lands (q : ReturnPair P Q F G (r+100) b d) (e : d ≤ 1/100000)
    (a : PeriodChart P F B r) (i : x ∈ Icc (-1:ℝ) 0) (p : w ∈ box x r) (j : Suits b x k) :
    (crossing P F G B k w).re ∈ shortInterval ∧ |(crossing P F G B k w).im| < r+40 := by
  have m : (k:ℝ) ≤ 2 := by exact_mod_cast j.1
  exact j.inside p ((q.control e a i p j.1).2.trans (by linarith))
end Herman
end
end ANNS.ChapterIII.Dynamics
