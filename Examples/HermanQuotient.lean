import ANNSUedaBridge.HermanGlobal
open Set Filter Function Metric
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.CircleKAM ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {V H : CircleDeg1Liftˣ} {θ r : ℝ} {g : Circle ≃ₜ Circle} {u : PreservesUnitOrientation g}

example (c : Circuit V H θ) (s : 1 ≤ r) :
    ∀ᶠ k in atTop, ∃ (T : CircleDeg1Liftˣ) (J : ℂ → ℂ),
      Wide T J (alpha θ (2*k+1)) r ∧
      (RotationConjugate T (alpha θ (2*k+1)) → RotationConjugate V (alpha θ 0)) :=
  c.wide_returns s

example (h : IsHerman θ) (e : (V:CircleDeg1Lift).translationNumber = θ)
    (s : SmoothPair V) : RotationConjugate V θ := s.global_analytic h e

example (h : IsHerman θ) (a : Collar.RealAnalytic g u) (q : unitRotationNumber u = θ) :
    AnalyticRotation g θ := remark_3_11_analytic h a q

example (h : IsHerman θ) (a : Collar.RealAnalytic g u) (q : unitRotationNumber u = θ) :
    ∃ k : Circle ≃ₜ Circle, ∃ p : PreservesUnitOrientation k,
      Collar.RealAnalytic k p ∧ Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
      ∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z) := remark_3_11_global h a q
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.Suits
#print axioms ANNS.ChapterIII.Dynamics.Herman.predicted
#print axioms ANNS.ChapterIII.Dynamics.Herman.predicted_succ
#print axioms ANNS.ChapterIII.Dynamics.Herman.Suits.inside
#print axioms ANNS.ChapterIII.Dynamics.Herman.predicted_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.crossing
#print axioms ANNS.ChapterIII.Dynamics.Herman.crossing_succ
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair.crossing_start
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair.control
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair.lands
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnPair.iterate_scale
#print axioms ANNS.ChapterIII.Dynamics.Herman.realCrossing
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.crossing_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.exchangeBox
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.exchange_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.exchange_chart
#print axioms ANNS.ChapterIII.Dynamics.Herman.Compatible.exchange_boxes
#print axioms ANNS.ChapterIII.Dynamics.Herman.Prepared.wide
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.wide_returns
#print axioms ANNS.ChapterIII.Dynamics.Herman.uniform_tails
#print axioms ANNS.ChapterIII.Dynamics.Herman.Circuit.global_analytic
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.normalized_global
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.global_analytic
#print axioms ANNS.ChapterIII.Dynamics.Herman.smooth_of_lift
#print axioms ANNS.ChapterIII.Dynamics.Herman.rotation_at_angle
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_global
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_analytic
