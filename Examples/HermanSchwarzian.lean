import ANNSUedaBridge.HermanSchwarzianNext
open Set Filter Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {V H : CircleDeg1Liftˣ} {θ x M L a t E K u : ℝ} {k n i : ℕ}

example {f g : ℝ → ℝ} (p : PositiveAnalytic f) (q : PositiveAnalytic g) (x : ℝ) :
    schwarzian (f ∘ g) x = schwarzian f (g x) * (deriv g x)^2 + schwarzian g x :=
  schwarzian_comp p q x

example (d : ScaleControl V k t E M)
    (p : 0 < K) (b : ∀ x, |schwarzian (V:CircleDeg1Lift) x| ≤ K) (o : i ≤ k) (x : ℝ) :
    (bend V i t x)^2 ≤ 2*K*(E^2*M) := d.bend_sq p b o x

example (c : Circuit V H θ) :
    ∃ E, 0 < E ∧ ∀ u, 0 < u → ∀ᶠ i in atTop, ∃ x, FlatReturn V H θ (2*i) x E u :=
  c.flat_returns

example (d : FlatReturn V H θ n x E u) (r : u ≤ 1/16) :
    velocity V (delay θ n) x = 1 ∧ backwardLength V θ n x ∈ Ioo (0:ℝ) 2 ∧
      |velocity V (delay θ (n+1)) x - 1| ≤ 16*u :=
  ⟨d.first_velocity,d.backward r,d.next_velocity r⟩
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.nonlinearity
#print axioms ANNS.ChapterIII.Dynamics.Herman.schwarzian
#print axioms ANNS.ChapterIII.Dynamics.Herman.PositiveAnalytic
#print axioms ANNS.ChapterIII.Dynamics.Herman.PositiveAnalytic.reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.PositiveAnalytic.diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.PositiveAnalytic.second
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.positiveAnalytic
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.iterate
#print axioms ANNS.ChapterIII.Dynamics.Herman.nonlinearity_comp
#print axioms ANNS.ChapterIII.Dynamics.Herman.schwarzian_comp
#print axioms ANNS.ChapterIII.Dynamics.Herman.deriv_turn
#print axioms ANNS.ChapterIII.Dynamics.Herman.period_deriv
#print axioms ANNS.ChapterIII.Dynamics.Herman.nonlinearity_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.schwarzian_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.nonlinearity_id
#print axioms ANNS.ChapterIII.Dynamics.Herman.schwarzian_id
#print axioms ANNS.ChapterIII.Dynamics.Herman.periodic_max
#print axioms ANNS.ChapterIII.Dynamics.Herman.critical_dominates
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.schwarzian_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.schwarzian_iterate
#print axioms ANNS.ChapterIII.Dynamics.Herman.scale_schwarzian
#print axioms ANNS.ChapterIII.Dynamics.Herman.bend
#print axioms ANNS.ChapterIII.Dynamics.Herman.bend_zero
#print axioms ANNS.ChapterIII.Dynamics.Herman.bend_next
#print axioms ANNS.ChapterIII.Dynamics.Herman.ScaleControl.schwarzian_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.nonlinearity_iterate_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.ScaleControl.bend_sq
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatOrbit
#print axioms ANNS.ChapterIII.Dynamics.Herman.ScaleControl.flatten
#print axioms ANNS.ChapterIII.Dynamics.Herman.amplitude
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.arc
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.positive
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.flat_returns
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatOrbit.positive
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.small
#print axioms ANNS.ChapterIII.Dynamics.Herman.log_velocity
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatOrbit.log_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatOrbit.velocity_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.lap_deriv
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.first_velocity
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.first_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.lap_mvt
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.offset_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.before
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.lap_commute
#print axioms ANNS.ChapterIII.Dynamics.Herman.backwardLength
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.location
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.backward
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.mean_next
#print axioms ANNS.ChapterIII.Dynamics.Herman.FlatReturn.next_velocity
