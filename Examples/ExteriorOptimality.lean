import ANNSUedaBridge.ExteriorOptimality
open Set Function Metric
open ANNS.ChapterIII ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
noncomputable section
section
variable {θ r δ ε R : ℝ} {z : ℂ} {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {g : Circle ≃ₜ Circle} {f : ℂ → ℂ}

example (w : Perez.ExteriorHolomorphic K h) (p : 0 < δ)
    (s : K ⊆ closedBall 0 δ) (a : 1 < ‖z‖) :
    ‖h z‖ ≤ δ * ‖z‖ := exterior_size w p s a

example (q : 1 < r) (u : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ δ * r ≤ R := exterior_scale q u

example (u : ExternalFormula f h g) (w : Perez.ExteriorHolomorphic K h)
    (iv : f '' K = K) (i : InjOn f (ball 0 R)) (a : AnalyticOnNhd ℂ f (ball 0 R))
    (pr : PreservesUnitOrientation g) (n : unitRotationNumber pr = θ) (p : 0 < r)
    (t : 0 < δ) (s : K ⊆ closedBall 0 δ) (b : δ * Real.exp (2*Real.pi*(r+1)) ≤ R) :
    ∃ (V : CircleDeg1Liftˣ) (H : ℂ → ℂ), Wide V H θ r ∧
      ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x) :=
  u.wide w iv i a pr n p t s b

example (a : QuadraticCompacta θ) (h : Irrational θ) :
    LocalObstruction θ ↔ ¬ IsBrjuno θ := a.local_iff h

example (h : Irrational θ) (b : IsBrjuno θ) (p : 0 < r) :
    LocalOnStrip θ r := local_on_strip h b p

example (h : Irrational θ) (p : 0 < r) (a : ¬ IsBrjuno θ → QuadraticCompacta θ) :
    LocalOnStrip θ r ↔ IsBrjuno θ := remark_3_11_local_optimal h p a

example (a : QuadraticCompacta θ) (b : ¬ IsBrjuno θ) (p : 0 < r) (e : 0 < ε) :
    ∃ (g : Circle ≃ₜ Circle) (pr : PreservesUnitOrientation g),
      Collar.RealAnalytic g pr ∧ unitRotationNumber pr = θ ∧
      ∀ (μ : Circle) (k : Circle ≃ₜ Circle), (∀ z, g (k z) = k (μ*z)) →
        ¬ Welding.HolomorphicTrace k := by
  obtain ⟨g,pr,_,_,j,n,_,_,_,q⟩ := remark_3_11_local_failure a b p e
  exact ⟨g,pr,j,n,fun μ k => q μ k k.surjective⟩
end
end
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.inverseChart
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.inverseChart_zero
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.inverseChart_limit
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.inv_out
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.inverseChart_analytic
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.inverseChart_disk
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.exterior_inverse_lower
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.exterior_size
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.exterior_size_band
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.exterior_scale
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.exteriorMap
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.exterior_branch
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.joinOuter
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch.join
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.join_outer_extends
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reflectPoint
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reflectPoint_norm
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reflectPoint_twice
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reflectPoint_injective
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reflectPoint_circle
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.mirror_point
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.mirror_analytic
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.mirror_extends
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.extendOuter
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.extend_outer_eq
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.extend_outer_in
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.extend_outer_extends
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.inner_reflect
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch.reflected_hol
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch.inner
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch.outer
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.on_rim
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch.no_zero
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch.inner_iff
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch.outer_iff
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch.reflected_inj
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.RingExtension
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.OuterBranch.extend
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.analytic_log_at
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.exp_unique_real
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.logarithmic_lift
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.exp_turn_band
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ring_width_pos
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ring_proj
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.open_band_convex
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.RingExtension.log_lift
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.RingExtension.wide
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ExternalFormula.wide
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.QuadraticCompacta
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.QuadraticCompacta.of_branches
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.NoTrace
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.NoTrace.not_conjugate
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.QuadraticCompacta.wide
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.QuadraticCompacta.local_obstruction
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.QuadraticCompacta.local_iff
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.QuadraticCompacta.counterexample
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.LocalOnStrip
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.local_on_strip
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_local_optimal
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_local_failure
