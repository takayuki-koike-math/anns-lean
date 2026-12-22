import ANNSUedaBridge.HermanAbelLocalInverse
open Set Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {V : CircleDeg1Liftˣ} {b : ℝ → ℝ} {B F : ℂ → ℂ}
  {A : ℝ ≃o ℝ} {α ε r x : ℝ}
example (u : SmoothPair V) (p : 0 < (V:CircleDeg1Lift).translationNumber) :
    (∃ b, Fundamental V b) ↔ ∃ A, Normalizes V A := fundamental_iff u p

example (u : SmoothPair V) (p : 0 < (V:CircleDeg1Lift).translationNumber)
    (a : Fundamental V b) :
    ∃ A : ℝ ≃o ℝ, Normalizes V A ∧ EqOn A.symm b (Icc 0 1) := a.normalize u p

example (a : PeriodChart V F B r) (p : 1 ≤ r) (q : Quiet V F α ε (r+100)) :
    ∃ A, Compatible V B A := a.compatible p q

example (c : Compatible V B A) (a : PeriodChart V F B r)
    (j : 1 ≤ r) (p : 0 < firstLength V) (h : x ∈ shortInterval) :
    invFun B x = (A (firstLength V*x):ℂ) := c.inverse a j p h
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental
#print axioms ANNS.ChapterIII.Dynamics.Herman.prolong
#print axioms ANNS.ChapterIII.Dynamics.Herman.prolong_integer
#print axioms ANNS.ChapterIII.Dynamics.Herman.prolong_next
#print axioms ANNS.ChapterIII.Dynamics.Herman.prolong_start
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.closed
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.germ_zero
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.germ
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.local_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.inv
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.nat
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.int
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.power
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.smooth
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.positive
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.increases
#print axioms ANNS.ChapterIII.Dynamics.Herman.orbit_above
#print axioms ANNS.ChapterIII.Dynamics.Herman.orbit_below
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.onto
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.abel
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.normalize
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fundamental.continue_on
#print axioms ANNS.ChapterIII.Dynamics.Herman.fundamental_of_coordinate
#print axioms ANNS.ChapterIII.Dynamics.Herman.fundamental_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.longInterval
#print axioms ANNS.ChapterIII.Dynamics.Herman.shortInterval
#print axioms ANNS.ChapterIII.Dynamics.Herman.unit_inside
#print axioms ANNS.ChapterIII.Dynamics.Herman.short_inside
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.buffer
#print axioms ANNS.ChapterIII.Dynamics.Herman.realChart
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.real_value
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.real_reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.axis_deriv
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.real_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.real_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.fundamental
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.compatible
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.re_bounds
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.back_inside
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.match_at
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.inverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.undo
