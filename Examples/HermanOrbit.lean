import ANNSUedaBridge.HermanOrbitEstimate
open Set Filter Function Metric
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
open ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {α ε H : ℝ} {V : CircleDeg1Liftˣ} {F : ℂ → ℂ} {z : ℂ}
example (a : Quiet V F α ε H) : axisPoint V (digit α) < 1 ∧ 1 < axisPoint V (digit α+1) :=
  ⟨a.before,a.after⟩

example (a : Quiet V F α ε H) (e : ε ≤ 1/4) (x : ℝ) (p : ‖z‖ ≤ H) :
    ‖unitStep V F x z - z‖ ≤ 16*(ε/H)*stride V x := a.unit_bound e x p

example (a : Quiet V F α ε H) (e : ε ≤ 1/4) {n : ℕ} (h : n ≤ digit α)
    (p : ‖z‖ ≤ H-10) :
    F^[n] (firstLength V*z) ∈ band (α*H+10) ∧
      ‖normalized V F n z - z‖ ≤ 16*(ε/H) := (a.return_segment e).1 n h z p

example (a : Quiet V F α ε H) (e : ε ≤ 1/4) (b : ‖z‖ ≤ H-10) :
    AnalyticAt ℂ (transport V F α) z ∧
      ‖transport V F α z - (z-overhang V α)‖ ≤ 20*(ε/H) :=
  ⟨a.transport_hol e b,a.transport_error e b⟩

example (a : Quiet V F α ε H) (e : ε ≤ 1) (b : ‖z‖ ≤ H) :
    ‖scaled V F z - (z+1)‖ ≤ 2*(ε/H^2) := a.discrepancy_bound e b
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.stride
#print axioms ANNS.ChapterIII.Dynamics.Herman.axisPoint
#print axioms ANNS.ChapterIII.Dynamics.Herman.digit
#print axioms ANNS.ChapterIII.Dynamics.Herman.stride_one
#print axioms ANNS.ChapterIII.Dynamics.Herman.axis_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.axis_stride
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.one
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.height
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.rate
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.rate_one
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.rate_height
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.forward
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.stride_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.axis_increases
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.stride_error
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.stride_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.stride_small
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.footprint
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.motion_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.digit_lt
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.digit_ge
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.before
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.after
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.in_unit
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.last_stride
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.disk
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.disk_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.disk_slope
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.increment
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.real_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.rate_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.stride_dist
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.stride_lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.next_lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.endpoint
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.endpoint_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.disc_point
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.dslope_inc
#print axioms ANNS.ChapterIII.Dynamics.Herman.sec
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.sec_deriv
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.sec_difference
#print axioms ANNS.ChapterIII.Dynamics.Herman.sec_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.sec_next
#print axioms ANNS.ChapterIII.Dynamics.Herman.unitStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.step_diff
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.ratio
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.unit_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.normalized
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.normalize_zero
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.unscale
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.propagate
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.accumulated
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.normal_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.stay
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.inside
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.iterate
#print axioms ANNS.ChapterIII.Dynamics.Herman.transport
#print axioms ANNS.ChapterIII.Dynamics.Herman.overhang
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.transport_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.overhang_bounds
#print axioms ANNS.ChapterIII.Dynamics.Herman.distortion
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.distortion_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.transport_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.transport_error
#print axioms ANNS.ChapterIII.Dynamics.Herman.firstLength
#print axioms ANNS.ChapterIII.Dynamics.Herman.scaled
#print axioms ANNS.ChapterIII.Dynamics.Herman.discrepancy
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.scale_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.scale_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.discrepancy_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.discrepancy_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.restrict
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.transport_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.scaled_axis
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.scalar_one
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.disc_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.disc_real
#print axioms ANNS.ChapterIII.Dynamics.Herman.Quiet.return_segment
