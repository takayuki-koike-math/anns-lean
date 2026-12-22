import ANNSUedaBridge.HermanGermCircle
open Set Filter
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.CircleKAM ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {T W : CircleDeg1Liftˣ} {θ r D : ℝ} {n : ℕ}

example (s : SmoothPair T) (p : 0 < (T:CircleDeg1Lift).translationNumber) :
    ∃ A : ℝ ≃o ℝ, Normalizes T A := s.normalize p

example {A : ℝ ≃o ℝ} (a : Normalizes T A)
    (k : (T:CircleDeg1Lift).translationNumber = θ) (p : 0 < θ)
    (e : ∀ x : ℝ, (W:CircleDeg1Lift) x = A (A.symm x + 1)) :
    (W:CircleDeg1Lift).translationNumber = θ⁻¹ := a.quotient_number k p e

example (h : Irrational θ) (a : RealObstruction (alpha θ n)) : RealObstruction θ :=
  a.tail h

example (b : InverseStep D) (l : 1 ≤ D) (h : Irrational θ) :
    GloballyLinearizable θ ↔ IsHerman θ := b.global_iff l h
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.flat_real_germ
#print axioms ANNS.ChapterIII.Dynamics.Herman.germScale
#print axioms ANNS.ChapterIII.Dynamics.Herman.germScale_mirror
#print axioms ANNS.ChapterIII.Dynamics.Herman.flat_eventually
#print axioms ANNS.ChapterIII.Dynamics.Herman.germScale_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.germScale_edge
#print axioms ANNS.ChapterIII.Dynamics.Herman.germAxis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.germ_near
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.germ_reg
#print axioms ANNS.ChapterIII.Dynamics.Herman.Welded.germ_seam
#print axioms ANNS.ChapterIII.Dynamics.Herman.flat_chart
#print axioms ANNS.ChapterIII.Dynamics.Herman.pathCurve
#print axioms ANNS.ChapterIII.Dynamics.Herman.pathCurve_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.pathCurve_deriv
#print axioms ANNS.ChapterIII.Dynamics.Herman.EndpointPath
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.path
#print axioms ANNS.ChapterIII.Dynamics.Herman.EndpointPath.margin
#print axioms ANNS.ChapterIII.Dynamics.Herman.EndpointPath.inverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.EndpointPath.transition
#print axioms ANNS.ChapterIII.Dynamics.Herman.EndpointPath.error
#print axioms ANNS.ChapterIII.Dynamics.Herman.EndpointPath.fundamental
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.fundamental
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.normalize
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.quotient_number
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealObstruction
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealObstruction.add_integer
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealObstruction.restore
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealObstruction.inverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealObstruction.gauss
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealObstruction.tail
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.signal
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.tangent
#print axioms ANNS.ChapterIII.Dynamics.Herman.BoundedLift.smooth_pair
#print axioms ANNS.ChapterIII.Dynamics.Herman.InverseStep.real_obstruction
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.analytic_circle
#print axioms ANNS.ChapterIII.Dynamics.Herman.GloballyLinearizable
#print axioms ANNS.ChapterIII.Dynamics.Herman.GloballyLinearizable.not_obstruction
#print axioms ANNS.ChapterIII.Dynamics.Herman.global_iff_not_obstruction
#print axioms ANNS.ChapterIII.Dynamics.Herman.InverseStep.global_iff
