module

public import ANNS.ChapterIII.PerezJordanLog
public import ANNS.ChapterI.RoucheFactors

/-! # ANNS v1.2, III.3.27. Transport winding through a zero-free family of loops -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open ANNS.RootContinuity.Rouche Complex

/-- A family may be extended constantly past either end of the homotopy.
Only the values at parameter zero and one enter the conclusion. -/
theorem transport {F : ℝ × ℝ → ℂ} (hc : Continuous F) (hn : ∀ p, F p ≠ 0)
    (he : ∀ s, F (s,1) = F (s,0)) {n : ℕ}
    (h : HasTurns (fun t ↦ F (0,t)) n) : HasTurns (fun t ↦ F (1,t)) n := by
  obtain ⟨u,hu,eu⟩ := Jordan.log_lift (0,0) hc hn
  have endpt (s : ℝ) : exp (u (s,1) - u (s,0)) = 1 := by
    rw [exp_sub,eu,eu,he,div_self (hn _)]
  have e := constant_logarithm (f := fun s ↦ u (s,1) - u (s,0)) (by fun_prop) endpt 1 0
  obtain ⟨a,ha,ea,hf⟩ := h
  refine ⟨fun t ↦ a t + (u (1,t) - u (0,t)),by fun_prop,?_,fun t ↦ ?_⟩
  · simp only [ea]
    linear_combination e
  rw [← add_assoc,exp_add,hf,exp_sub,eu,eu,mul_div_cancel₀ _ (hn _)]

theorem turns_zero {a : ℝ → ℂ} (ha : Continuous a) (he : a 1 = a 0) :
    HasTurns (fun t ↦ exp (a t)) 0 :=
  ⟨a,ha,he,fun t ↦ by simp⟩

theorem turns_pow {a : ℝ → ℂ} (ha : HasTurns a 1) (m : ℕ) :
    HasTurns (fun t ↦ a t ^ m) m := by
  induction m with
  | zero => simpa only [pow_zero] using constant_turns (one_ne_zero : (1:ℂ) ≠ 0)
  | succ m ih => simpa only [pow_succ] using ih.mul ha

end ANNS.ChapterIII.Dynamics.Perez.Periodic
