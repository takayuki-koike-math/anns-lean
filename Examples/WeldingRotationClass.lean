import ANNSUedaBridge.WeldingLiftConclusion
open Set
open scoped ContDiff
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Welding
open ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {θ : ℝ} {k l : ℂ → ℂ} {g h : Circle ≃ₜ Circle}
  {o : PreservesUnitOrientation g} {b : PreservesUnitOrientation h}

example (a : Diffeo k l) : PreservesUnitOrientation a.homeo := a.orientation
example (a : SmoothDisc θ k) : IsBrjuno θ ∧ ¬ IsHerman θ :=
  ⟨a.arithmetic.1,a.arithmetic.2.1⟩

example (a : SmoothCounterexample θ g h o b) :
    ContDiff ℝ ∞ (unitOrientationLift b : CircleDeg1Lift) ∧ ¬ ANNS.ChapterIII.Dynamics.Collar.RealAnalytic h b :=
  ⟨a.regular.1,a.not_realAnalytic⟩

example (a : SmoothCounterexample θ g h o b) (μ : Circle) (H : Circle → Circle)
    (s : Function.Surjective H) (e : ∀ z, g (H z) = H (μ*z)) :
    ¬ HolomorphicTrace H := a.no_surjection μ H s e

example :
    ∃ θ : ℝ, IsBrjuno θ ∧ ¬ IsHerman θ ∧
      ∃ (g h : Circle ≃ₜ Circle) (o : PreservesUnitOrientation g)
        (b : PreservesUnitOrientation h), SmoothCounterexample θ g h o b := by
  obtain ⟨θ,_,_,u,v,_,e⟩ := remark_3_11_smooth_rotation
  exact ⟨θ,u,v,e⟩
end
end
#print axioms ANNS.ChapterIII.Dynamics.Welding.projected_log
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothTrace.contDiff_lift
#print axioms ANNS.ChapterIII.Dynamics.Welding.projectedPath
#print axioms ANNS.ChapterIII.Dynamics.Welding.tangentFactor
#print axioms ANNS.ChapterIII.Dynamics.Welding.tangent_nonzero
#print axioms ANNS.ChapterIII.Dynamics.Welding.projected_deriv
#print axioms ANNS.ChapterIII.Dynamics.Welding.projected_id
#print axioms ANNS.ChapterIII.Dynamics.Welding.projected_mem
#print axioms ANNS.ChapterIII.Dynamics.Welding.Diffeo.speed
#print axioms ANNS.ChapterIII.Dynamics.Welding.Diffeo.orientation
#print axioms ANNS.ChapterIII.Dynamics.Welding.Diffeo.realAnalytic
#print axioms ANNS.ChapterIII.Dynamics.Welding.RegularCircle
#print axioms ANNS.ChapterIII.Dynamics.Welding.regular_of_traces
#print axioms ANNS.ChapterIII.Dynamics.Welding.Diffeo.regular
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothOnly.rotates
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothOnly.angle
#print axioms ANNS.ChapterIII.Dynamics.Welding.trace_of_realAnalytic
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothOnly.no_rotation
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothOnly.no_trace
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothOnly.non_herman
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothDisc.linearizable
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothDisc.brjuno
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothDisc.separate
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothDisc.arithmetic
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothCounterexample
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothOnly.example_data
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothCounterexample.not_realAnalytic
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothCounterexample.no_rotation
#print axioms ANNS.ChapterIII.Dynamics.Welding.SmoothCounterexample.no_surjection
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_of_smooth_disk
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_smooth_rotation
