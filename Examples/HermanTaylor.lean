import ANNSUedaBridge.HermanTaylorOrbits
open Set Filter Function Metric
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {V H : CircleDeg1Liftˣ} {θ r t R K E u d : ℝ} {k i : ℕ} {F : ℂ → ℂ} {w : ℂ}

example (p : SmoothPair V) : ∃ F r K, TaylorControl V F r K := p.taylor

example (h : TaylorControl V F r K) (o : FlatOrbit V k t E u)
    (p : TaylorRoom r K E R u d) (x : ℝ) (l : i ≤ k) (z : ‖w‖ ≤ R-1) :
    AnalyticAt ℂ (trajectory V F t x i) w ∧ ‖trajectory V F t x i w-w‖ ≤ d :=
  h.propagate o p x l z

example (c : Circuit V H θ) :
    ∃ F : ℂ → ℂ, (∀ y : ℝ, F y = ((V:CircleDeg1Lift) y : ℂ)) ∧
      ∀ R : ℝ, 0 < R → ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∀ᶠ k in atTop, ∃ x : ℝ,
        let t := minLength V θ (2*k) x
        0 < t ∧ ∀ j ≤ delay θ (2*k+1), ∀ y : ℝ, ∃ G : ℂ → ℂ,
          AnalyticOnNhd ℂ G (closedBall 0 R) ∧ (∀ w ∈ closedBall 0 R, ‖G w - w‖ ≤ d) ∧
          ∀ w : ℂ, F^[j] (y+t*w) = (((V:CircleDeg1Lift)^[j] y:ℝ):ℂ) +
            (localScale V t y j:ℂ)*G w := c.complex_returns
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.disk_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.compact_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.oscillation
#print axioms ANNS.ChapterIII.Dynamics.Herman.slope_twice
#print axioms ANNS.ChapterIII.Dynamics.Herman.third_remainder
#print axioms ANNS.ChapterIII.Dynamics.Herman.third_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.axis_derivative
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.first
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.second
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.lower_deriv
#print axioms ANNS.ChapterIII.Dynamics.Herman.taylorPart
#print axioms ANNS.ChapterIII.Dynamics.Herman.perSlope
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.normal_form
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.nonlinearity_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.taylor
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.taylor
#print axioms ANNS.ChapterIII.Dynamics.Herman.localStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.quadraticJet
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.jet_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.localStep_error_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.local_error
#print axioms ANNS.ChapterIII.Dynamics.Herman.localCost
#print axioms ANNS.ChapterIII.Dynamics.Herman.localCost_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.step_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.step_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.corrected
#print axioms ANNS.ChapterIII.Dynamics.Herman.corrected_sub
#print axioms ANNS.ChapterIII.Dynamics.Herman.corrected_error
#print axioms ANNS.ChapterIII.Dynamics.Herman.errorCost
#print axioms ANNS.ChapterIII.Dynamics.Herman.errorCost_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.correct
#print axioms ANNS.ChapterIII.Dynamics.Herman.trajectory
#print axioms ANNS.ChapterIII.Dynamics.Herman.halfBend
#print axioms ANNS.ChapterIII.Dynamics.Herman.halfBend_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatOrbit.half
#print axioms ANNS.ChapterIII.Dynamics.Herman.localStep_identity
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.trajectory_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorRoom
#print axioms ANNS.ChapterIII.Dynamics.Herman.taylor_room
#print axioms ANNS.ChapterIII.Dynamics.Herman.TraceEstimate
#print axioms ANNS.ChapterIII.Dynamics.Herman.TraceEstimate.near
#print axioms ANNS.ChapterIII.Dynamics.Herman.TraceEstimate.bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.TraceEstimate.succ
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.trace
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.propagate
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnRoom
#print axioms ANNS.ChapterIII.Dynamics.Herman.TaylorControl.rooms
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnRoom.approx
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.complex_returns
