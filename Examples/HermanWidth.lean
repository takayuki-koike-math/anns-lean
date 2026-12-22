import ANNSUedaBridge.HermanWidthBound
open Set Function Metric
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {θ r t : ℝ} {F : ℂ → ℂ} {V : CircleDeg1Liftˣ}
example (h : Irrational θ) (b : IsBrjuno θ) :
    reserve θ 0 ≤ 384 * Herman.phi θ + 6912 := reserve_by_phi h b

example (i : ℕ) : wt (level i) 57 ≤ slopeCost i := slope_estimate i

example (h : Irrational θ) (b : IsBrjuno θ) (p : 0 < t)
    (a : reserve θ 0 ≤ t)
    (n : (V:CircleDeg1Lift).translationNumber = θ)
    (v : AnalyticOnNhd ℂ F (band (48*t)))
    (u : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ))
    (m : ∀ z ∈ band (48*t), ‖F z - (z+θ)‖ ≤ Real.exp (-64)) :
    ∃ H, Chart H (32*t) t (1/2) ∧ ∀ z ∈ band (32*t), F (H z) = H (z+θ) :=
  first_scale h b p a n v u m

example (h : Irrational θ) (b : IsBrjuno θ) (u : Wide V F θ r)
    (p : 664000 * (1 + Herman.phi θ) ≤ r) :
    RotationConjugate V θ := u.rotation_conjugate h b ((threshold_linear h).trans p)

example (h : Irrational θ) (b : IsBrjuno θ) (u : Wide V F θ r)
    (p : sufficientWidth θ ≤ r) :
    ∃ L : CircleDeg1Liftˣ, Welding.HolomorphicTrace (unitCircleHomeomorph L) ∧
      Welding.HolomorphicTrace (unitCircleHomeomorph L).symm ∧
      ∀ z, unitCircleHomeomorph V (unitCircleHomeomorph L z) =
        unitCircleHomeomorph L (point θ * z) := by
  obtain ⟨_,L,_,_,_,_,w⟩ :=
    remark_3_11_quantitative (g:=unitCircleHomeomorph V) h b u p (point_map V)
  exact ⟨L,w⟩
end
end
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.inverse_root_sum
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.gauge_nonneg
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.weights_by_phi
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reserve_by_phi
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.slopeCost
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.slopeUsed
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.slope_zero
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.slope_next
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.slope_max
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.slope_estimate
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.InitialRoom
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Early
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.InitialRoom.amount
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.InitialRoom.start
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Early.ready
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Early.step
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.InitialRoom.iterate
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.InitialRoom.late
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Approx.process
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.InitialRoom.conjugacy
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.first_scale
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.sufficientWidth
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.threshold_large
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.threshold_linear
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.reserve_chart
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.phi_chart
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.phi_lift
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.conjugacy_at_width
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.rotation_conjugate
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.width_lt
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.width_by_phi
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_quantitative
