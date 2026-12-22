import ANNSUedaBridge.NewtonSiegel
open Set Filter Metric Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Newton
open scoped Topology
noncomputable section
section
variable {θ r d ε : ℝ} {N : ℕ} {μ : ℂ} {f : ℂ → ℂ}

example (hθ : ANNS.ChapterI.Diophantine θ) :
    ∃ N : ℕ, Arithmetic (ANNS.ChapterIII.SmallCycles.rot θ) N := arithmetic hθ
example (a : Arithmetic μ N) (h : AnalyticOnNhd ℂ f (closedBall 0 r))
    (e : f 0 = 0) (e' : deriv f 0 = 0) (b : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ ε)
    (hd : 0 < d) (hd' : 2*d < r) (hr : r ≤ 1) :
    ∃ u, Correction μ f u (r-2*d) (loss N d * ε) :=
  a.correction h e e' b hd hd' hr
example (a : Arithmetic μ N) (b : Rotation μ f r ε) (hd : 0 < d) (hd' : 5*d < r)
    (hr : r ≤ 1) (he : ε ≤ d) (hm : loss N d * ε ≤ d/2) :
    ∃ u, Near u (r-3*d) d (loss N d * ε) ∧
      Rotation μ (moved f u (r-3*d)) (r-5*d) (loss N d * ε / d * ε) :=
  a.step b hd hd' hr he hm
example (a : Arithmetic μ N) (b : Rotation μ f (radius d) (target N d))
    (hd : 0 < d) (hd' : d ≤ 1/64) : Transfer.Confined f (1/4-2*d) (radius d) :=
  a.confined hd hd' b
example (a : Arithmetic μ N) (ha : AnalyticAt ℂ f 0) (hz : f 0 = 0)
    (hd : deriv f 0 = μ) : ∃ g, Linearizing f μ g := a.linearize ha hz hd
example (ha : AnalyticAt ℂ f 0) (hz : f 0 = 0)
    (hd : deriv f 0 = μ) (hθ : ANNS.ChapterI.Diophantine θ)
    (he : μ = Complex.exp ((2 * Real.pi * θ:ℝ) * Complex.I)) :
    ∃ h, Linearizing f μ h ∧ ∀ k, Linearizing f μ k → k =ᶠ[𝓝 0] h :=
  remark_3_13_i ha hz hd hθ he
end
end
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic
#print axioms ANNS.ChapterIII.Dynamics.Newton.arithmetic
#print axioms ANNS.ChapterIII.Dynamics.Newton.geometric
#print axioms ANNS.ChapterIII.Dynamics.Newton.factor
#print axioms ANNS.ChapterIII.Dynamics.Newton.loss
#print axioms ANNS.ChapterIII.Dynamics.Newton.factor_pos
#print axioms ANNS.ChapterIII.Dynamics.Newton.loss_pos
#print axioms ANNS.ChapterIII.Dynamics.Newton.sum_bound
#print axioms ANNS.ChapterIII.Dynamics.Newton.steps
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic.correct
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic.summable
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic.identity
#print axioms ANNS.ChapterIII.Dynamics.Newton.Correction
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic.correction
#print axioms ANNS.ChapterIII.Dynamics.Newton.change
#print axioms ANNS.ChapterIII.Dynamics.Newton.inverse
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.inside
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.reg
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.lipschitz
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.half
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.nonsingular
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.approx
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.inj
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.image
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.back
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.locate
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.preimage
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.unwind
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.analytic
#print axioms ANNS.ChapterIII.Dynamics.Newton.Rotation
#print axioms ANNS.ChapterIII.Dynamics.Newton.residual
#print axioms ANNS.ChapterIII.Dynamics.Newton.moved
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.conjugate
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.preserves
#print axioms ANNS.ChapterIII.Dynamics.Newton.Rotation.maps
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.reduction
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic.step
#print axioms ANNS.ChapterIII.Dynamics.Newton.radius
#print axioms ANNS.ChapterIII.Dynamics.Newton.target
#print axioms ANNS.ChapterIII.Dynamics.Newton.half_radius
#print axioms ANNS.ChapterIII.Dynamics.Newton.target_pos
#print axioms ANNS.ChapterIII.Dynamics.Newton.loss_target
#print axioms ANNS.ChapterIII.Dynamics.Newton.next
#print axioms ANNS.ChapterIII.Dynamics.Newton.loss_small
#print axioms ANNS.ChapterIII.Dynamics.Newton.target_small
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic.advance
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.iterate
#print axioms ANNS.ChapterIII.Dynamics.Newton.Near.distance
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic.bounded
#print axioms ANNS.ChapterIII.Dynamics.Newton.shrink
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic.confined
#print axioms ANNS.ChapterIII.Dynamics.Newton.Arithmetic.linearize
#print axioms ANNS.ChapterIII.Dynamics.remark_3_13_i
