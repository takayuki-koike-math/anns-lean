import ANNSUedaBridge.HermanCrossingCriterion
open Set Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {V W : CircleDeg1Liftˣ} {B F G : ℂ → ℂ}
  {A : ℝ ≃o ℝ} {α ε r x y u : ℝ} {z : ℂ}

example (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/4) (h : x ∈ Icc (-1:ℝ) 0) :
    ∃ k : ℕ, k ≤ 2 ∧ -x-overhang V α + k ∈ Icc (0:ℝ) 1 := q.fits e h

example (a : BoxChart W u x r G) (b : BoxChart W u y r F)
    (p : z ∈ box x r) (j : z ∈ box y r) : G z = F z := a.agree b p j

example (a : PeriodChart V F B r) (s : 1 ≤ r)
    (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/100000) :
    ∃ (W : CircleDeg1Liftˣ) (G : ℂ → ℂ), ForwardStep V W α ∧
      Wide W G (Int.fract α⁻¹) r := a.induce s q e

example (a : HasCharts ε) (e : ε ≤ 1/100000) : CanInduce ε := a.induction e

example (p : 0 < ε) (e : ε ≤ 1/100000) (a : HasCharts ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ (g : Circle ≃ₜ Circle)
      (V : CircleDeg1Liftˣ), (V:CircleDeg1Lift).translationNumber = Int.fract θ →
      (∀ x : ℝ, g (CircleKAM.point x) = CircleKAM.point ((V:CircleDeg1Lift) x)) →
      (AnalyticRotation g θ ↔ AtWidth θ V R) := remark_3_11_of_charts p e a
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.box
#print axioms ANNS.ChapterIII.Dynamics.Herman.box_open
#print axioms ANNS.ChapterIII.Dynamics.Herman.box_convex
#print axioms ANNS.ChapterIII.Dynamics.Herman.box_in
#print axioms ANNS.ChapterIII.Dynamics.Herman.box_magnitude
#print axioms ANNS.ChapterIII.Dynamics.Herman.box_input
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fits
#print axioms ANNS.ChapterIII.Dynamics.Herman.correction_exists
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.fits
#print axioms ANNS.ChapterIII.Dynamics.Herman.offset
#print axioms ANNS.ChapterIII.Dynamics.Herman.Fits.inside
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.minus
#print axioms ANNS.ChapterIII.Dynamics.Herman.across
#print axioms ANNS.ChapterIII.Dynamics.Herman.across_succ
#print axioms ANNS.ChapterIII.Dynamics.Herman.offset_succ
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.across_start
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.offset_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.across_control
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.across_lands
#print axioms ANNS.ChapterIII.Dynamics.Herman.endpoint
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.real_input
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.scaled_iterates
#print axioms ANNS.ChapterIII.Dynamics.Herman.realCross
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.across_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.along
#print axioms ANNS.ChapterIII.Dynamics.Herman.inducedBox
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.inducedBox_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoxChart
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.chart
#print axioms ANNS.ChapterIII.Dynamics.Herman.shiftBox
#print axioms ANNS.ChapterIII.Dynamics.Herman.box_sub
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoxChart.shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.boxes
#print axioms ANNS.ChapterIII.Dynamics.Herman.re_box
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoxChart.agree
#print axioms ANNS.ChapterIII.Dynamics.Herman.Corridor
#print axioms ANNS.ChapterIII.Dynamics.Herman.corridor_of_boxes
#print axioms ANNS.ChapterIII.Dynamics.Herman.Corridor.signal
#print axioms ANNS.ChapterIII.Dynamics.Herman.Corridor.tangent
#print axioms ANNS.ChapterIII.Dynamics.Herman.Corridor.univalent
#print axioms ANNS.ChapterIII.Dynamics.Herman.Corridor.wide
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.induce
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodChart.induce
#print axioms ANNS.ChapterIII.Dynamics.Herman.HasCharts
#print axioms ANNS.ChapterIII.Dynamics.Herman.HasCharts.induction
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_of_charts
