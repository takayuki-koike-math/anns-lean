import ANNSUedaBridge.SingularObstruction
open Set Filter Metric Function
open ANNS.ChapterIII ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.SingularAngle
noncomputable section
section
variable {t x θ : ℝ} {q : ℕ} {V : CircleDeg1Liftˣ}

example (t x : ℝ) : 0 < deriv (wave t) x := wave_positive t x

example (t : ℝ) : AnalyticOnNhd ℝ (↑(diffeo t)⁻¹ : CircleDeg1Lift) univ :=
  inverse_analytic t

example (t : ℝ) (p : ℤ) (hq : 0 < q) :
    {x ∈ Icc (0:ℝ) 1 | (lift t)^[q] x = x+p}.Finite := finite_periodic t p hq

example : Dense exceptional := exceptional_dense angle_continuous

example {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∃ (t : ℝ) (V : CircleDeg1Liftˣ), angle t ∈ Ioo a b ∧ Irrational (angle t) ∧
      (V : CircleDeg1Lift) 0 = 0 ∧ Factor t V ∧ Singular V ∧
      ∀ H, Factor t H → ¬ AbsolutelyContinuousOnInterval H 0 1 :=
  all_intervals hab ha hb

example (h : Singular V) (h₀ : (V:CircleDeg1Lift) 0 = 0) :
    ¬ AbsolutelyContinuousOnInterval (V:CircleDeg1Lift) 0 1 ∧
    ¬ AbsolutelyContinuousOnInterval (↑V⁻¹:CircleDeg1Lift) 0 1 := both h h₀

example : ∃ (F V : CircleDeg1Liftˣ) (θ : ℝ), Irrational θ ∧
    AnalyticOnNhd ℝ (F:CircleDeg1Lift) univ ∧
    Semiconj (unitCircleHomeomorph V) (unitCircleHomeomorph F)
      (fun z => Circle.exp (2*Real.pi*θ) * z) ∧
    ¬ AbsolutelyContinuousOnInterval (V:CircleDeg1Lift) 0 1 := by
  obtain ⟨F,V,θ,h,_,a,_,_,_,e,_,u,_⟩ := remark_3_11_singular
  exact ⟨F,V,θ,h,a,e,u⟩

example : ∃ (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g),
    AnalyticOnNhd ℝ (unitOrientationLift p : CircleDeg1Lift) univ ∧
    ∀ (θ : ℝ) (η : Circle ≃ₜ Circle) (e : PreservesUnitOrientation η),
      Semiconj η g (fun z => Circle.exp (2*Real.pi*θ) * z) →
      ¬ AbsolutelyContinuousOnInterval (unitOrientationLift e : CircleDeg1Lift) 0 1 := by
  obtain ⟨g,p,_,_,_,ha,_,h⟩ := remark_3_11_no_ac
  exact ⟨g,p,ha,h⟩
end
end
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.wave
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.wave_analytic
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.wave_derivative
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.wave_positive
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.wave_strict
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.lift
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.lift_continuous
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.lift_unit
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.diffeo
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.analytic
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.iterates
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.entire
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.entire_reg
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.critical
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.entire_iterate
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.not_translation
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.restrict_iterates
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.finite_periodic
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.escape
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.angle
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.Factor
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.Factor.iterate
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.back
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.Factor.drift
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.back_continuous
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.small_variation
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.node
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.node_zero
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.node_last
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.node_mono
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.node_length
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.node_mem
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.touched
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.touched_card
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.touched_mem
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.fine
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.mass
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.length
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.total
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.Concentrated
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.mass_small
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.near_rational
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.segments
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.admissible
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.read_segments
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.ac_bound
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.Singular
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.Singular.not_ac
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.Singular.inverse_not_ac
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.singular_of_all
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.angle_mono
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.onto
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.last_at_level
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.strong
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.dense_strong
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.exceptional
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.exceptional_dense
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.inverse_analytic
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.both
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.select
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.angle_continuous
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.normalized
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.all_intervals
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.conjugate
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_singular
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.factor_of_projected
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.canonical_analytic
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.obstruction
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_no_ac
