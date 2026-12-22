import ANNSUedaBridge.HermanReserveCriterion
open Filter
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Renormalization
open ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {α C r ε : ℝ}
example (p : 0 < α) (l : α < 1) (q : 0 ≤ r) :
    r ≤ padded α r ∧ padded α r ≤ 17*r := padded_bounds p l q

example (h : Irrational α) (p : 0 < α) (l : α < 1)
    (c : 256 ≤ C) (u : 4*C ≤ r) :
    ∃ s D : ℝ, 1 ≤ s ∧ Growth C (Real.log α⁻¹) r s ∧
      WindowBound C α r (padded (Int.fract α⁻¹) s+100) D := reserved_windows h p l c u

example (e : 0 < ε) :
    ∃ C : ℝ, 256 ≤ C ∧ ∀ α : ℝ, Irrational α → 0 < α → α < 1 →
      ∀ (V : CircleDeg1Liftˣ) (r : ℝ), 4*C ≤ r → Ready padded α r V →
        ∃ (s : ℝ) (F : ℂ → ℂ), 1 ≤ s ∧ Growth C (Real.log α⁻¹) r s ∧
          Quiet V F α ε (padded (Int.fract α⁻¹) s+100) := one_window e

example (e : 0 < ε) (u : CanInduce ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ V,
      AtWidth θ V R ↔ CircleKAM.RotationConjugate V (alpha θ 0) :=
  threshold_of_induction e u
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.padded
#print axioms ANNS.ChapterIII.Dynamics.Herman.padded_bounds
#print axioms ANNS.ChapterIII.Dynamics.Herman.padded_margin
#print axioms ANNS.ChapterIII.Dynamics.Herman.scaled_cost
#print axioms ANNS.ChapterIII.Dynamics.Herman.digit_pair
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth.log_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth.lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth.scaled
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth.bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth.log
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth.growth
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth.margin
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth.gap
#print axioms ANNS.ChapterIII.Dynamics.Herman.padded_cap
#print axioms ANNS.ChapterIII.Dynamics.Herman.WindowBound
#print axioms ANNS.ChapterIII.Dynamics.Herman.HighWidth.window
#print axioms ANNS.ChapterIII.Dynamics.Herman.LowWidth
#print axioms ANNS.ChapterIII.Dynamics.Herman.LowWidth.lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.LowWidth.growth
#print axioms ANNS.ChapterIII.Dynamics.Herman.LowWidth.price
#print axioms ANNS.ChapterIII.Dynamics.Herman.LowWidth.small_scale
#print axioms ANNS.ChapterIII.Dynamics.Herman.LowWidth.window
#print axioms ANNS.ChapterIII.Dynamics.Herman.reserved_windows
#print axioms ANNS.ChapterIII.Dynamics.Herman.payment
#print axioms ANNS.ChapterIII.Dynamics.Herman.cost_for
#print axioms ANNS.ChapterIII.Dynamics.Herman.WindowBound.buffer
#print axioms ANNS.ChapterIII.Dynamics.Herman.WindowBound.exponential
#print axioms ANNS.ChapterIII.Dynamics.Herman.WindowBound.pay
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet
#print axioms ANNS.ChapterIII.Dynamics.Herman.WindowBound.quiet
#print axioms ANNS.ChapterIII.Dynamics.Herman.one_window
#print axioms ANNS.ChapterIII.Dynamics.Herman.CanInduce
#print axioms ANNS.ChapterIII.Dynamics.Herman.single_of_induction
#print axioms ANNS.ChapterIII.Dynamics.Herman.threshold_of_induction
