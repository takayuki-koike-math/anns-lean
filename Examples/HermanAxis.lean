import ANNSUedaBridge.HermanAxisConstruction
open Set
open ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {A d r : ℝ} {F J : ℂ → ℂ} {V : CircleDeg1Liftˣ}

example (a : PeriodData A d r F J) (f : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) :
    Fundamental V (axisInterval A J) ∧ Fundamental (rigid 1) (axisInterval A (discAngle A d)) :=
  ⟨a.axis_weld f,a.axis_disc⟩

example (a : PeriodData A d r F J) (s : SmoothPair V)
    (b : (V:CircleDeg1Lift).translationNumber = A)
    (f : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) :
    ∃ W, BoundedLift W (quotientLift A d F J) A⁻¹ r :=
  a.axis_bounded s b f

example : QuotientConstruction := quotient_construction
example : ∃ D : ℝ, 1 ≤ D ∧ InverseStep D := universal_inverse_step
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.axisInterval
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.interval_bounds
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.interval_smooth
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.interval_weld
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.axis_weld
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.interval_disc
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.axis_disc
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.change_unit
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.unit_next
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.unit_number
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.axis_range
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.axis_recover
#print axioms ANNS.ChapterIII.Dynamics.Herman.physicalSegment
#print axioms ANNS.ChapterIII.Dynamics.Herman.segment_param
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.axis_match
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.segment_wide
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.unit_overlap
#print axioms ANNS.ChapterIII.Dynamics.Herman.identify_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.axis_identify
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.axis_bounded
#print axioms ANNS.ChapterIII.Dynamics.Herman.quotient_construction
#print axioms ANNS.ChapterIII.Dynamics.Herman.universal_inverse_step
