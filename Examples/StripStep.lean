import ANNSUedaBridge.CircleBrjunoStep
open Set Filter Metric Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
open scoped Topology
noncomputable section
section
variable {θ k q R r d A B : ℝ} {F H : ℂ → ℂ} {z : ℂ} {V : CircleDeg1Liftˣ}
example (h : Data V F θ R) (c : Chart H r A B) :
    ∃ x : ℝ, error F H θ x = 0 := h.vanish c
example (u : Ready V F H θ R r A B k q d) (hz : z ∈ band (r-d)) :
    ‖secondError F H θ q z‖ ≤ wt k 112 := u.second hz
example (u : Ready V F H θ R r A B k q d) :
    ‖coeff (normalized F H θ) 0‖ ≤ Real.exp (-109*k) := u.mean
example (u : Ready V F H θ R r A B k q d) :
    ∃ K, Chart K (r-4*d) (A+d) (B+d) ∧
      (∀ z ∈ band (r-4*d), ‖error F K θ z‖ ≤ Real.exp (-64*(k*(3/2)))) ∧
      ∀ z ∈ band (r-4*d), ‖K z-H z‖ ≤ d := u.step
end
end
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OnAxis.real
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OnAxis.derivative
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.lower
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.nonzero
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.upper
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.dperiod
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.axis_reg
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.axis_deriv
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.axis_pos
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.unit
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.real_match
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.error
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Data
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Data.vanish
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Data.axis
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.maps
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Chart.source
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Data.error_hol
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.normalized
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Data.periodic
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Data.signal
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Data.normalize
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.cauchy
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.slope_bound
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.second
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Data.taylor
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wt
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wt_pos
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wt_mul
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wt_le
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wt_double
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wt_add
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.wt_le
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Stage.loss
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.tolerance_step
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.update
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.delta
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.improve
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.margin'
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.quotient
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.amplitude
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.remainder
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.change
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.increment
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.tangent
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.next
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.chain
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.secondError
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.cancel
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.second
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.cross
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.mod_mean
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.mean
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.reduce
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Ready.step
