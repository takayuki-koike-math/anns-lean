import ANNSUedaBridge.HermanFractionUnivalent
open Set Filter
open scoped Topology
open ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {A d r : ℝ} {F J : ℂ → ℂ} {z w : ℂ} {W : CircleDeg1Liftˣ}

example (a : PeriodData A d r F J) (i : ∀ᶠ z in 𝓝 w, InAnnulus r z) :
    AnalyticAt ℂ (rotationRatio A d F J) w := a.ratio_analytic i

example (a : PeriodData A d r F J) (p : 1000*d ≤ A) :
    fixedHeight A d ∈ band (1/2) ∧ quotientLift A d F J (fixedHeight A d) = fixedHeight A d :=
  a.lift_mark p

example (a : PeriodData A d r F J) : InjOn (quotientLift A d F J) (band r) :=
  a.lift_univalent

example (a : PeriodData A d r F J)
    (b : ∀ x : ℝ, quotientLift A d F J x = ((W:CircleDeg1Lift) x:ℂ))
    (j : (W:CircleDeg1Lift).translationNumber = A⁻¹) :
    BoundedLift W (quotientLift A d F J) A⁻¹ r := a.lift_bounded b j
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.discTerm
#print axioms ANNS.ChapterIII.Dynamics.Herman.discRatio
#print axioms ANNS.ChapterIII.Dynamics.Herman.rotationRatio
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.den_ne
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.den_norm
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.term_small
#print axioms ANNS.ChapterIII.Dynamics.Herman.term_den_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.term_den_ne
#print axioms ANNS.ChapterIII.Dynamics.Herman.fraction_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.ratio_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.ratio_regular
#print axioms ANNS.ChapterIII.Dynamics.Herman.punctured_away
#print axioms ANNS.ChapterIII.Dynamics.Herman.eventually_offMarks
#print axioms ANNS.ChapterIII.Dynamics.Herman.defect
#print axioms ANNS.ChapterIII.Dynamics.Herman.discTerm_mul
#print axioms ANNS.ChapterIII.Dynamics.Herman.discRatio_sub
#print axioms ANNS.ChapterIII.Dynamics.Herman.defect_zero
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.ratio_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.ratio_at_mark
#print axioms ANNS.ChapterIII.Dynamics.Herman.defect_continuous
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.ratio_continuous
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.ratio_analytic
#print axioms ANNS.ChapterIII.Dynamics.Herman.inAnnulus_nhds
#print axioms ANNS.ChapterIII.Dynamics.Herman.discBack_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.ratio_numerator
#print axioms ANNS.ChapterIII.Dynamics.Herman.ratio_denominator
#print axioms ANNS.ChapterIII.Dynamics.Herman.discRatio_image
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.ratio_image
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.factor_value
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.ratio_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.unitRatio
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_ne
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.unitRatio_reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.unitRatio_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.unitRatio_integer
#print axioms ANNS.ChapterIII.Dynamics.Herman.angleLog
#print axioms ANNS.ChapterIII.Dynamics.Herman.angle_norm
#print axioms ANNS.ChapterIII.Dynamics.Herman.angle_ne
#print axioms ANNS.ChapterIII.Dynamics.Herman.turn_log
#print axioms ANNS.ChapterIII.Dynamics.Herman.angleLog_small
#print axioms ANNS.ChapterIII.Dynamics.Herman.angular_add
#print axioms ANNS.ChapterIII.Dynamics.Herman.angular_unique
#print axioms ANNS.ChapterIII.Dynamics.Herman.quotientLift
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.lift_reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.lift_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.quotientLift_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.lift_turn
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.lift_image
#print axioms ANNS.ChapterIII.Dynamics.Herman.fixedHeight
#print axioms ANNS.ChapterIII.Dynamics.Herman.fixedHeight_im
#print axioms ANNS.ChapterIII.Dynamics.Herman.fixedHeight_turn
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.lift_mark
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.lift_signal
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.lift_univalent
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.lift_bounded
