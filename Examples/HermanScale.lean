import ANNSUedaBridge.HermanScaleMultiplier
open Set
open ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {A d r : ℝ} {F J : ℂ → ℂ} {z w : ℂ}

example (h : Spacious A d r) :
    min A d ≤ 2 * A * (1 - markRadius A d ^ 2) := h.denominator

example (h : Spacious A d r) (i : InAnnulus r w) (m : offMarks (markRadius A d) w) :
    ∃ z ∈ branchRegion A d, periodExp A z = discBack (markRadius A d) w := h.valid i m

example (a : PeriodData A d r F J) (i : InAnnulus r w) (m : offMarks (markRadius A d) w) :
    AnalyticAt ℂ (stepFactor A d F J) w := a.factor_reg i m

example (a : PeriodData A d r F J) (w : ℂ) :
    A * ‖stepFactor A d F J w - periodExp A 1‖ ≤ 1/500 := a.factor_scaled w
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.markRadius
#print axioms ANNS.ChapterIII.Dynamics.Herman.bandRadius
#print axioms ANNS.ChapterIII.Dynamics.Herman.expMargin
#print axioms ANNS.ChapterIII.Dynamics.Herman.mark_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.bandRadius_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.margin_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.height
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.mark_lt
#print axioms ANNS.ChapterIII.Dynamics.Herman.bandRadius_one
#print axioms ANNS.ChapterIII.Dynamics.Herman.margin_one
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.mark_square
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.product
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.plain
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.min_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.mark_weight
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.denominator
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.norm_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.product_small
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.no_collision
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_add
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_neg
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_mark
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_norm_arg
#print axioms ANNS.ChapterIII.Dynamics.Herman.exp_error
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_small
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_centered
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.avoids
#print axioms ANNS.ChapterIII.Dynamics.Herman.InAnnulus
#print axioms ANNS.ChapterIII.Dynamics.Herman.turn_nonzero
#print axioms ANNS.ChapterIII.Dynamics.Herman.turn_modulus
#print axioms ANNS.ChapterIII.Dynamics.Herman.turn_annulus
#print axioms ANNS.ChapterIII.Dynamics.Herman.discShift
#print axioms ANNS.ChapterIII.Dynamics.Herman.discBack
#print axioms ANNS.ChapterIII.Dynamics.Herman.offMarks
#print axioms ANNS.ChapterIII.Dynamics.Herman.discBack_identity
#print axioms ANNS.ChapterIII.Dynamics.Herman.discBack_reverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.discBack_ne
#print axioms ANNS.ChapterIII.Dynamics.Herman.discBack_reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_sub_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.Spacious.valid
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.valid_reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_real
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_one
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_one_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_close
#print axioms ANNS.ChapterIII.Dynamics.Herman.stepFactor
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.factor_reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.factor_scaled
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.factor_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.factor_change
