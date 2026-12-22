import ANNSUedaBridge.HermanMotionReduction
open Set
open ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {A d M s r : ℝ} {F J : ℂ → ℂ} {V : CircleDeg1Liftˣ}

example (a : BoundedLift V F A s) (z : ℂ) (p : |z.im|+1 ≤ s) :
    ‖motion F A z‖ ≤ 6 * Real.exp (|z.im|-s) := a.exponential p

example :
    ∃ M : ℝ, 0 < M ∧ ∀ {A r s : ℝ}, ANNS.ChapterIII.Dynamics.Herman.Room (stepFloor M) A r s →
      ∀ {V : CircleDeg1Liftˣ} {F : ℂ → ℂ}, BoundedLift V F A s →
        ∃ J, PeriodData A (s-edgeLoss M) r F J := universal_period_data

example (a : PeriodData A d r F J) {z : ℂ} (p : |z.re| < 1/16)
    (i : crossBand d z) : J (z+A)+1 = edgeMove A d F (J z+1) + A :=
  a.overlap_unit p i

example (b : QuotientConstruction) : ∃ D : ℝ, 1 ≤ D ∧ InverseStep D :=
  b.inverse
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.unit_mode
#print axioms ANNS.ChapterIII.Dynamics.Herman.unit_oscillation
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.exponential
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.mirror
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeLoss
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeLoss_lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeLoss_exp
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.edge
#print axioms ANNS.ChapterIII.Dynamics.Herman.MotionBound
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.uniform_motion
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeMove
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeMove_inner
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeMove_outer
#print axioms ANNS.ChapterIII.Dynamics.Herman.MotionBound.near
#print axioms ANNS.ChapterIII.Dynamics.Herman.MotionBound.reg_inside
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeMove_reg_outside
#print axioms ANNS.ChapterIII.Dynamics.Herman.clearOfCuts
#print axioms ANNS.ChapterIII.Dynamics.Herman.MotionBound.buffer
#print axioms ANNS.ChapterIII.Dynamics.Herman.MotionBound.local_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious
#print axioms ANNS.ChapterIII.Dynamics.Herman.stepFloor
#print axioms ANNS.ChapterIII.Dynamics.Herman.stepFloor_large
#print axioms ANNS.ChapterIII.Dynamics.Herman.height_tall
#print axioms ANNS.ChapterIII.Dynamics.Herman.minimum_cost
#print axioms ANNS.ChapterIII.Dynamics.Herman.Room.log_gap
#print axioms ANNS.ChapterIII.Dynamics.Herman.Room.space
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData
#print axioms ANNS.ChapterIII.Dynamics.Herman.universal_period_data
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.inner
#print axioms ANNS.ChapterIII.Dynamics.Herman.crossBand
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.overlap
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.overlap_unit
#print axioms ANNS.ChapterIII.Dynamics.Herman.QuotientConstruction
#print axioms ANNS.ChapterIII.Dynamics.Herman.QuotientConstruction.chartStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.QuotientConstruction.inverse
