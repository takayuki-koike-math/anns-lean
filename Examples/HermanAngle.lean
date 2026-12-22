import ANNSUedaBridge.HermanAngleUpdate
open Set
open ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {A d r : ℝ} {F J : ℂ → ℂ} {z w : ℂ}

example (a : Spacious A d r) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => (discAngle A d t).re) x ∧
    0 < deriv (fun t : ℝ => (discAngle A d t).re) x :=
  ⟨a.angle_axis x,a.angle_positive x⟩

example (a : Spacious A d r) (i : z ∈ band 4) :
    |(discAngle A d z).im| ≤ (1/A+2/d)*|z.im| := a.angle_height i

example (a : Spacious A d r) :
    discAngle A d (z+A) = discAngle A d z + 1 := angle_period a.pos z d

example (a : PeriodData A d r F J) (i : z ∈ branchRegion A d) (h : z ∈ band 3) :
    quotientLift A d F J (discAngle A d z) = discAngle A d (advanceAt A d F J z) :=
  a.angle_update i h
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.discWeight
#print axioms ANNS.ChapterIII.Dynamics.Herman.correctionAngle
#print axioms ANNS.ChapterIII.Dynamics.Herman.discAngle
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_norm
#print axioms ANNS.ChapterIII.Dynamics.Herman.weight_norm
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.exponent
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.weight_lt
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.weight_slit
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.weight_control
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.weight_ne
#print axioms ANNS.ChapterIII.Dynamics.Herman.angle_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.band_neg
#print axioms ANNS.ChapterIII.Dynamics.Herman.angular_neg
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angle_turn
#print axioms ANNS.ChapterIII.Dynamics.Herman.weight_neg_mul
#print axioms ANNS.ChapterIII.Dynamics.Herman.weight_conj
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angle_real
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angle_im
#print axioms ANNS.ChapterIII.Dynamics.Herman.angularTerm
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.weight_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.correction_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.term_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.angleError
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.error_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angle_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.error_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.combine_terms
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angle_positive
#print axioms ANNS.ChapterIII.Dynamics.Herman.angle_zero
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.relative_angle
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angle_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.vertical_norm
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angle_height
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angular_small
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angle_central
#print axioms ANNS.ChapterIII.Dynamics.Herman.small_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.angle_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.angle_update
