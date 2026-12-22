module

public import ANNSUedaBridge.HermanCrossingStart

/-! # ANNS III.3.11. The first two extra periods keep the image in the inverse chart. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}

theorem Quiet.across_control (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/100000)
    (a : PeriodChart V F B r) (h : x ∈ Icc (-1:ℝ) 0) (p : z ∈ box x r) (l : k ≤ 2) :
    AnalyticAt ℂ (across V F B α k) z ∧
      ‖across V F B α k z - offset V α k z‖ ≤ (2+k)/10000 := by
  induction k with
  | zero => simpa using q.across_start e a h p
  | succ k ih =>
    have u := Nat.le_of_succ_le l
    obtain ⟨b,w⟩ := ih u
    have m : (k:ℝ) ≤ 2 := by exact_mod_cast u
    have j := q.offset_bound (by linarith) h p u
    have v : ‖across V F B α k z‖ ≤ r+100 := by
      linarith [norm_le_norm_sub_add (across V F B α k z) (offset V α k z)]
    refine ⟨?_,?_⟩
    · rw [show across V F B α (k+1) = scaled V F ∘ across V F B α k from
        funext fun t => across_succ V F B α k t]
      exact (q.scale_hol (by linarith) v).comp b
    rw [across_succ,offset_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (across V F B α k z+1) _).trans
    rw [add_sub_add_right_eq_sub,Nat.cast_succ]
    have u₁ := q.discrepancy_bound (by linarith) v
    unfold discrepancy at u₁
    linarith [div_le_self q.tolerance.le (one_le_pow₀ q.one (n:=2))]

theorem Quiet.across_lands (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/100000)
    (a : PeriodChart V F B r) (h : x ∈ Icc (-1:ℝ) 0) (p : z ∈ box x r) (j : Fits V α x k) :
    (across V F B α k z).re ∈ shortInterval ∧ |(across V F B α k z).im| < r+40 := by
  have m : (k:ℝ) ≤ 2 := by exact_mod_cast j.1
  exact j.inside p ((q.across_control e a h p j.1).2.trans (by linarith))

end Herman
end
end ANNS.ChapterIII.Dynamics
