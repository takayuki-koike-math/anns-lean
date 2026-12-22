import ANNSUedaBridge.HermanLevelsControl
open Set Filter Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {V H : CircleDeg1Liftˣ} {θ x M L a t E : ℝ} {k n i : ℕ}

example (h : Irrational θ) (n : ℕ) :
    signedError θ (n+1) = -(alpha θ (n+1)) * signedError θ n :=
  signedError_ratio h n

example (s : SmoothPair V) (h : Irrational θ)
    (e : (V:CircleDeg1Lift).translationNumber = alpha θ 0) :
    ∃ H, Circuit V H θ := s.circuit h e

example (c : Circuit V H θ) (n : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (delay θ (n+1)), offsetAt (lap V θ n) ((V:CircleDeg1Lift)^[i] x) ≤ 3 :=
  c.return_sum n x

example (c : Circuit V H θ) : ∃ E, 0 < E ∧ ∀ M, 0 < M →
    ∀ᶠ k in atTop, ∃ x, Shortest V H θ (2*k) x M ∧
      ScaleControl V (delay θ (2*k+1)) (minLength V θ (2*k) x) E M :=
  c.controls

example (d : ScaleControl V k t E M) (a : ℝ) (h : i ≤ k) :
    ∑ j ∈ Finset.range i, (localScale V t a j)^2 ≤ E^2*M := d.squares a h
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.offsetAt
#print axioms ANNS.ChapterIII.Dynamics.Herman.offset_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.offset_cont
#print axioms ANNS.ChapterIII.Dynamics.Herman.sum_offset
#print axioms ANNS.ChapterIII.Dynamics.Herman.alpha_range
#print axioms ANNS.ChapterIII.Dynamics.Herman.tail_match
#print axioms ANNS.ChapterIII.Dynamics.Herman.delay
#print axioms ANNS.ChapterIII.Dynamics.Herman.turns
#print axioms ANNS.ChapterIII.Dynamics.Herman.signedError
#print axioms ANNS.ChapterIII.Dynamics.Herman.delay_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.delay_mono
#print axioms ANNS.ChapterIII.Dynamics.Herman.delay_reduced
#print axioms ANNS.ChapterIII.Dynamics.Herman.signedError_ratio
#print axioms ANNS.ChapterIII.Dynamics.Herman.error_upper
#print axioms ANNS.ChapterIII.Dynamics.Herman.signed_small
#print axioms ANNS.ChapterIII.Dynamics.Herman.signed_positive
#print axioms ANNS.ChapterIII.Dynamics.Herman.signed_limit
#print axioms ANNS.ChapterIII.Dynamics.Herman.iterateShift
#print axioms ANNS.ChapterIII.Dynamics.Herman.iterateShift_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.lap
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.contDiff
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.circuit
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.lap_formula
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.offset_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.commute
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.return_sum
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.levels
#print axioms ANNS.ChapterIII.Dynamics.Herman.turn_uniform
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.small
#print axioms ANNS.ChapterIII.Dynamics.Herman.min_turn
#print axioms ANNS.ChapterIII.Dynamics.Herman.Shortest
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.shortest
#print axioms ANNS.ChapterIII.Dynamics.Herman.minLength
#print axioms ANNS.ChapterIII.Dynamics.Herman.Shortest.lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.Shortest.upper
#print axioms ANNS.ChapterIII.Dynamics.Herman.Shortest.right
#print axioms ANNS.ChapterIII.Dynamics.Herman.Shortest.left
#print axioms ANNS.ChapterIII.Dynamics.Herman.Shortest.cross
#print axioms ANNS.ChapterIII.Dynamics.Herman.velocity
#print axioms ANNS.ChapterIII.Dynamics.Herman.logSlope
#print axioms ANNS.ChapterIII.Dynamics.Herman.slopeSum
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.differentiable
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.velocity_exp
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.velocity_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.SlopeBound
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.slope_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Shortest.log_variation
#print axioms ANNS.ChapterIII.Dynamics.Herman.localScale
#print axioms ANNS.ChapterIII.Dynamics.Herman.Shortest.speed_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.stretchCost
#print axioms ANNS.ChapterIII.Dynamics.Herman.stretch_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.ScaleControl
#print axioms ANNS.ChapterIII.Dynamics.Herman.Shortest.control
#print axioms ANNS.ChapterIII.Dynamics.Herman.ScaleControl.positive
#print axioms ANNS.ChapterIII.Dynamics.Herman.ScaleControl.partial
#print axioms ANNS.ChapterIII.Dynamics.Herman.ScaleControl.squares
#print axioms ANNS.ChapterIII.Dynamics.Herman.localScale_start
#print axioms ANNS.ChapterIII.Dynamics.Herman.localScale_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.controls
