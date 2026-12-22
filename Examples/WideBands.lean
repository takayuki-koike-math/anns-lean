import ANNSUedaBridge.WideWitness
open Set Filter Metric Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
open scoped Topology
noncomputable section
section
variable {θ ν r A B : ℝ} {H : ℂ → ℂ}
variable {F : ℂ → ℂ} {V : CircleDeg1Liftˣ}
example (w : Wide V F θ r) (h : 2 ≤ r) (z : ℂ) (hz : z ∈ band (r/2)) :
    ‖F z - (z+θ)‖ ≤ 48*Real.exp (-r) := w.half h hz
example (w : Wide V F θ r) : AnalyticOnNhd ℝ (↑V⁻¹:CircleDeg1Lift) univ :=
  w.real_analytic.2
example (θ : ℝ) (P : CircleDeg1Liftˣ → Prop) :
    ArbitrarilyWide θ P ↔ ArbitrarilyClose θ P := wide_iff_close θ P
example (h : Irrational θ) (b : IsBrjuno θ) : ¬ LocalObstruction θ :=
  fun a => a.not_brjuno h b
example (a : WideObstruction θ) (p : 0 < r) (q : 0 < ν) :
    ∃ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ), Wide V F θ r ∧
      (∀ z ∈ band r, ‖F z - (z+θ)‖ < ν) ∧ ¬ RotationConjugate V θ := by
  obtain ⟨V,F,w,_,_,s⟩ := ((wide_iff_local_obstruction θ).mp a).witness p q
  exact ⟨V,F,w,s⟩
example (h : Irrational θ) (b : IsBrjuno θ) (p : 0 < ν) :
    ∃ R : ℝ, 0 < R ∧ ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (g : Circle → Circle),
      (V:CircleDeg1Lift).translationNumber = θ →
      DifferentiableOn ℂ F (strip R) → InjOn F (strip R) →
      (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) →
      (∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x)) →
      ∃ H, InjOn H (band ν) ∧ ∀ z ∈ band ν, F (H z) = H (z+θ) := by
  obtain ⟨R,w,t⟩ := remark_3_11_wide h b p
  refine ⟨R,w,?_⟩
  intro V F g n u i v e
  obtain ⟨_,H,_,_,_,_,j,_,k⟩ := t V F g n u i v e
  exact ⟨H,j,k⟩
end
end
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.motion
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.axis
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.vanish
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.hol_motion
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.period
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.translate
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.signal
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.horizontal
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.average
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.im_zero
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.nonreal
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.above
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.line_imag
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.mirror
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Signal.difference
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.difference
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.growth
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.absorb
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.rise
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.coeff_decay
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.interior_mode
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.decay_one
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.fluctuation
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.near
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.half
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wideWidth
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.small
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.data
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.to_local
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wide_restriction
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_wide
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wide_of_close
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ArbitrarilyWide
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ArbitrarilyClose
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wide_iff_close
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.Wide.real_analytic
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.RotationConjugate
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.LocalObstruction
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.WideObstruction
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.wide_iff_local_obstruction
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.LocalObstruction.not_brjuno
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.WideObstruction.not_brjuno
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ArbitrarilyClose.simultaneous
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.LocalObstruction.witness
