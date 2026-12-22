import ANNSUedaBridge.HermanStability
open Set Filter Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
open ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {θ r R : ℝ} {V : CircleDeg1Liftˣ} {F : ℂ → ℂ} {g : Circle ≃ₜ Circle}
example (a : Traps V F r R) :
    RotationConjugate V (V:CircleDeg1Lift).translationNumber := a.conjugate

example {q : ℚ} (a : Traps V F r R) (t : (V:CircleDeg1Lift).translationNumber = (q:ℝ))
    (x : ℝ) : ((V:CircleDeg1Lift)^q.den) x = x + q.num := a.finite_order t x

example (d : BandLift V F R) :
    (∃ t : ℝ, Traps V F t R) ↔ RotationConjugate V (V:CircleDeg1Lift).translationNumber :=
  trapping_iff d.pos d.diff d.axis

example (d : BandLift V F R) (h : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) :
    (∃ θ, AnalyticRotation g θ) ↔
      ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, MapsTo (F^[n]) (strip t) (strip R) :=
  analyticRotation_iff d.pos d.diff d.axis h

example (u : PreservesUnitOrientation g) (a : Collar.RealAnalytic g u)
    (q : unitRotationNumber u = θ) (b : ¬ AnalyticRotation g θ) :
    ∃ R : ℝ, 0 < R ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip R) ∧
      ∀ t : ℝ, 0 < t → ∀ N : ℕ, ∃ z ∈ strip t, ∃ n > N, Exit F R z n := by
  obtain ⟨V,s,H,_,e,_,_,o⟩ := remark_3_11_stability a q
  exact ⟨s,e.pos,H,e.diff,o b⟩
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps
#print axioms ANNS.ChapterIII.Dynamics.Herman.strip_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.iterate_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.iterate_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.iterate_im
#print axioms ANNS.ChapterIII.Dynamics.Herman.real_shift_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.near_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.centered
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.center_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.center_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.center_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.cesaro
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.sum_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.cesaro_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.cesaro_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.normal
#print axioms ANNS.ChapterIII.Dynamics.Herman.realMean
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.mean_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.mean_monotone
#print axioms ANNS.ChapterIII.Dynamics.Herman.mean_zero
#print axioms ANNS.ChapterIII.Dynamics.Herman.mean_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.mean_change
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.mean_limit
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.lift
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.integer
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.deriv_fract
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.critical
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.backward
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.critical_back
#print axioms ANNS.ChapterIII.Dynamics.Herman.priorPoint
#print axioms ANNS.ChapterIII.Dynamics.Herman.prior_succ
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.prior
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.prior_deriv
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.distinct
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.positive
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.to_conjugacy
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.linearizes
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.strict
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.power
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.periodic
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.rational
#print axioms ANNS.ChapterIII.Dynamics.Herman.power_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.finiteSum
#print axioms ANNS.ChapterIII.Dynamics.Herman.finite_analytic
#print axioms ANNS.ChapterIII.Dynamics.Herman.finite_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.finite_coordinate
#print axioms ANNS.ChapterIII.Dynamics.Herman.finite_conjugacy
#print axioms ANNS.ChapterIII.Dynamics.Herman.MeanLimit.linearization
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.real_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.Traps.finite_order
#print axioms ANNS.ChapterIII.Dynamics.Herman.compact_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodic_strip
#print axioms ANNS.ChapterIII.Dynamics.Herman.analytic_strip
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift
#print axioms ANNS.ChapterIII.Dynamics.Herman.exists_band
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.thinner
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.push
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.back
#print axioms ANNS.ChapterIII.Dynamics.Herman.traps_of_rotation
#print axioms ANNS.ChapterIII.Dynamics.Herman.trapping_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.AnalyticRotation
#print axioms ANNS.ChapterIII.Dynamics.Herman.same_class_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.AnalyticRotation.lift
#print axioms ANNS.ChapterIII.Dynamics.Herman.circle_rotation
#print axioms ANNS.ChapterIII.Dynamics.Herman.strip_criterion
#print axioms ANNS.ChapterIII.Dynamics.Herman.analyticRotation_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.analytic_representative
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.finite_time
#print axioms ANNS.ChapterIII.Dynamics.Herman.Exit
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.exits
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_stability
