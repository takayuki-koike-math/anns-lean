import ANNSUedaBridge.HermanBranchMissing
open Set
open ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {A d r : ℝ} {F J : ℂ → ℂ} {z w : ℂ}

example (a : PeriodData A d r F J) (i : z ∈ straightRegion A d) (j : z ∈ crossingRegion A d) :
    crossStep A d F J z = straight J z := a.same i j

example (a : PeriodData A d r F J) (i : z ∈ branchRegion A d) (j : w ∈ branchRegion A d)
    (e : periodExp A z = periodExp A w) : unitAdvance A d F J z = unitAdvance A d F J w :=
  a.unit_agree i j e

example (a : PeriodData A d r F J) (i : z ∈ branchRegion A d) :
    AnalyticAt ℂ (cylinderStep A d F J) (periodExp A z) := a.step_reg i

example (a : PeriodData A d r F J) (v : ℂ) :
    ‖cylinderStep A d F J v-1‖ ≤ 1/10000 := a.step_bound v
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.outerBands
#print axioms ANNS.ChapterIII.Dynamics.Herman.straightRegion
#print axioms ANNS.ChapterIII.Dynamics.Herman.crossingRegion
#print axioms ANNS.ChapterIII.Dynamics.Herman.outerBands_open
#print axioms ANNS.ChapterIII.Dynamics.Herman.straightRegion_open
#print axioms ANNS.ChapterIII.Dynamics.Herman.crossingRegion_open
#print axioms ANNS.ChapterIII.Dynamics.Herman.outerBands_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.outerBands_clear
#print axioms ANNS.ChapterIII.Dynamics.Herman.straight_interior
#print axioms ANNS.ChapterIII.Dynamics.Herman.crossing_interior
#print axioms ANNS.ChapterIII.Dynamics.Herman.straight
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.straight_value
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.straight_size
#print axioms ANNS.ChapterIII.Dynamics.Herman.edgeTarget
#print axioms ANNS.ChapterIII.Dynamics.Herman.crossStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.edge_close
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.target_value
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.target_size
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.crossing_value
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.crossing_size
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.crossing_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.straight_eq_of
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.crossing_eq_of
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.straight_seam
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.same
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.offset
#print axioms ANNS.ChapterIII.Dynamics.Herman.short_period_overlap
#print axioms ANNS.ChapterIII.Dynamics.Herman.branchRegion
#print axioms ANNS.ChapterIII.Dynamics.Herman.advanceAt
#print axioms ANNS.ChapterIII.Dynamics.Herman.branchRegion_open
#print axioms ANNS.ChapterIII.Dynamics.Herman.advance_straight
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.advance_cross
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.advance_reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.branch_width
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.advance_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.unitAdvance
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.step_size
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.branch_choices
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.unit_agree
#print axioms ANNS.ChapterIII.Dynamics.Herman.cylinderStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.step_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.step_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_deriv
#print axioms ANNS.ChapterIII.Dynamics.Herman.PeriodData.step_reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodExp_exists
#print axioms ANNS.ChapterIII.Dynamics.Herman.missing_position
#print axioms ANNS.ChapterIII.Dynamics.Herman.missing_near
