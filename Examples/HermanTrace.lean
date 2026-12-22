import ANNSUedaBridge.HermanTraceTails
open Set Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.CircleKAM ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {V : CircleDeg1Liftˣ} {F : ℂ → ℂ} {θ D r : ℝ} {n : ℕ}
  {g : Circle ≃ₜ Circle} {o : PreservesUnitOrientation g}

example (a : BandLift V F r) :
    HasTrace (unitCircleHomeomorph V) ↔ ∃ t, Traps V F t r := trace_stability a

example (a : Collar.RealAnalytic g o) (n : unitRotationNumber o = θ) :
    HasTrace g ↔ AnalyticRotation g θ := analytic_trace_iff a n

example (h : Irrational θ) (n : ℕ) :
    GloballyLinearizable (alpha θ n) ↔ GloballyLinearizable θ := global_tail_iff h n

example :
    LocalObstruction θ ↔ ArbitrarilyClose θ NoTrace := local_obstruction_iff_trace

example (b : InverseStep D) (l : 1 ≤ D) (h : Irrational θ) (p : 0 < r) :
    LocalOnStrip θ r ↔ IsBrjuno θ := b.local_iff l h p
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.invariant_subcollar
#print axioms ANNS.ChapterIII.Dynamics.Herman.strip_collar
#print axioms ANNS.ChapterIII.Dynamics.Herman.turn_strip_mem
#print axioms ANNS.ChapterIII.Dynamics.Herman.turn_neighborhood
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.exp_agrees
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.traps_of_trace
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.trace_conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.BandLift.noTrace_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.SmoothPair.noTrace_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealObstruction.witness
#print axioms ANNS.ChapterIII.Dynamics.Herman.trace_witness
#print axioms ANNS.ChapterIII.Dynamics.Herman.local_obstruction_iff_trace
#print axioms ANNS.ChapterIII.Dynamics.Herman.local_on_strip_excludes
#print axioms ANNS.ChapterIII.Dynamics.Herman.InverseStep.local_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.HasTrace
#print axioms ANNS.ChapterIII.Dynamics.Herman.noTrace_iff_hasTrace
#print axioms ANNS.ChapterIII.Dynamics.Herman.hasTrace_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.analytic_trace_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.global_trace_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.trace_stability
#print axioms ANNS.ChapterIII.Dynamics.Herman.global_at_tail
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealObstruction.fract
#print axioms ANNS.ChapterIII.Dynamics.Herman.RealObstruction.advance
#print axioms ANNS.ChapterIII.Dynamics.Herman.global_tail_iff
