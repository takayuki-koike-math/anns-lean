import ANNSUedaBridge.HermanPairDescent
open Set Filter Function Metric
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.CircleKAM ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {V H : CircleDeg1Liftˣ} {θ r x : ℝ} {n : ℕ} {A : ℝ ≃o ℝ}

example (c : Circuit V H θ) (s : 1 ≤ r) :
    ∀ᶠ k in atTop, ∃ x, Prepared (localReturn V θ (2*k) x)
      (localReturn V θ (2*k+1) x) r := c.prepared s

variable (c : Circuit V H θ) (a : Normalizes (localReturn V θ n x) A)
  (l : 0 < signedError θ n)

include l in
example : (exchange a (c.return_commute n (n+1) x):CircleDeg1Lift).translationNumber =
    alpha θ (n+1) := c.exchange_number a l

include l in
example (h : RotationConjugate (exchange a (c.return_commute n (n+1) x)) (alpha θ (n+1))) :
    RotationConjugate V (alpha θ 0) := c.exchange_descend a l h
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.mul
#print axioms ANNS.ChapterIII.Dynamics.Herman.rigid_smooth
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.lap
#print axioms ANNS.ChapterIII.Dynamics.Herman.rebase
#print axioms ANNS.ChapterIII.Dynamics.Herman.rebase_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.rebase
#print axioms ANNS.ChapterIII.Dynamics.Herman.localReturn
#print axioms ANNS.ChapterIII.Dynamics.Herman.complexReturn
#print axioms ANNS.ChapterIII.Dynamics.Herman.localReturn_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.return_length
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.iterate_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.return_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.return_identity
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnRoom.first_exact
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnRoom.second_exact
#print axioms ANNS.ChapterIII.Dynamics.Herman.return_error_aux
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnRoom.first_disk
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnRoom.second_disk
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.period_length
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnRoom.pair
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.pairs
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair.axis_scale
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair.real
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair.stitch
#print axioms ANNS.ChapterIII.Dynamics.Herman.pair_tolerance
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair.compatible
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair.first_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Prepared
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.prepared
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.return_commute
#print axioms ANNS.ChapterIII.Dynamics.Herman.exchangeOrder
#print axioms ANNS.ChapterIII.Dynamics.Herman.exchange_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.exchange_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.exchange
#print axioms ANNS.ChapterIII.Dynamics.Herman.exchanged
#print axioms ANNS.ChapterIII.Dynamics.Herman.exchangeFactor
#print axioms ANNS.ChapterIII.Dynamics.Herman.exchangeFactor_mono
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.base_factor
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.factor_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.factor
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.factor_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.exchange_number
#print axioms ANNS.ChapterIII.Dynamics.Herman.two_periods
#print axioms ANNS.ChapterIII.Dynamics.Herman.factor_rigid
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.factor_continuous
#print axioms ANNS.ChapterIII.Dynamics.Herman.recover_factor
#print axioms ANNS.ChapterIII.Dynamics.Herman.recover_inverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.factor_smooth
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.of_smooth
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.exchange_descend
