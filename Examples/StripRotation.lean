import ANNSUedaBridge.CircleBrjunoLocal
open Set Filter Metric Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
open scoped Topology
noncomputable section
section
variable {θ ν r A B : ℝ} {H : ℂ → ℂ}
example (h : Irrational θ) (b : IsBrjuno θ) (hr : 0 < ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ),
      (V:CircleDeg1Lift).translationNumber = θ →
      DifferentiableOn ℂ F (strip ν) → (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
      (∀ z ∈ strip ν, ‖F z - (z+θ)‖ < ε) →
      ∃ H, Chart H (ν/2) (ν/64) (1/2) ∧ ∀ z ∈ band (ν/2), F (H z) = H (z+θ) :=
  local_chart h b hr
example (c : Chart H r A B) : InjOn H (band r) := c.univalent
example (c : Chart H r A B) : ∃ k : Circle ≃ₜ Circle,
    Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm := by
  obtain ⟨k,e⟩ := c.homeo
  exact ⟨k,c.traces e⟩
example (h : Irrational θ) (b : IsBrjuno θ) (hr : 0 < ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ),
      (V:CircleDeg1Lift).translationNumber = θ →
      DifferentiableOn ℂ F (strip ν) → (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
      (∀ z ∈ strip ν, ‖F z - (z+θ)‖ < ε) →
      ∃ L : CircleDeg1Liftˣ, AnalyticOnNhd ℝ (L:CircleDeg1Lift) univ ∧
        AnalyticOnNhd ℝ (↑L⁻¹:CircleDeg1Lift) univ ∧
        ∀ x, (V:CircleDeg1Lift) ((L:CircleDeg1Lift) x) = (L:CircleDeg1Lift) (x+θ) := by
  obtain ⟨ε,p,u⟩ := lifted h b hr
  refine ⟨ε,p,?_⟩
  intro V F a d e w
  obtain ⟨_,L,_,_,_,_,t⟩ := u V F a d e w
  exact ⟨L,t⟩
example (h : Irrational θ) (b : IsBrjuno θ) (hr : 0 < ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (g : Circle → Circle),
      (V:CircleDeg1Lift).translationNumber = θ →
      DifferentiableOn ℂ F (strip ν) → (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
      (∀ z ∈ strip ν, ‖F z - (z+θ)‖ < ε) →
      (∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) →
      ∃ k : Circle ≃ₜ Circle, Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
        ∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z) := by
  obtain ⟨ε,p,u⟩ := remark_3_11_local h b hr
  refine ⟨ε,p,?_⟩
  intro V F g a d e w r
  obtain ⟨k,_,s,t,c,_⟩ := u V F g a d e w r
  exact ⟨k,s,t,c⟩
end
end
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.width
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.movement
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.variation
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Room
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.start_index
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Room.later
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Room.radius
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.narrow
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.tol_small
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.tol_vanish
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Approx
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Room.start
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Approx.ready
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Approx.upgrade
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Process
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Room.sequence
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Process.travel
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Process.cauchy
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Process.limit
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Solution
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Solution.at_point
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Solution.close
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Solution.periodic
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Solution.axis
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Solution.analytic
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Solution.chart
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Solution.solves
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Room.conjugacy
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.band_convex
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.band_identity
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.lift_period
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.univalent
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.real_unit
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.strip
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.strip_open
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Room.local_chart
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.local_chart
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.lifted
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.turn
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.turn_hol
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.turn_formula
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.circle
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.turn_deriv
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.turn_equal
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.turn_int
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.add_int
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.descend
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.descend_turn
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.descend_hol
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.descend_inj
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.inverse_hol
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.point
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.all_points
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.lies
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.homeo
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.traces
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.real_action
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_local
