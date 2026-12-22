import ANNSUedaBridge.HermanReturnCriterion
open Set Filter Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Renormalization
open ANNS.ChapterIII.Dynamics.CircleKAM ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {θ C : ℝ} {P : ℕ → CircleDeg1Liftˣ} {F : ℕ → ℂ → ℂ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {A : ℝ ≃o ℝ}
example (p : 0 < θ) (a : Normalizes V A) :
    RotationConjugate (a.next θ) (Int.fract θ⁻¹) ↔ RotationConjugate V θ :=
  a.iff_conjugate p

example (s : Chain θ P) (h : Irrational θ) (n : ℕ) :
    (P n:CircleDeg1Lift).translationNumber = alpha θ n := s.number h n

example (h : IsHerman θ) :
    HasChain θ V ↔ RotationConjugate V (alpha θ 0) := hasChain_iff h

example (h : IsHerman θ) {g : Circle ≃ₜ Circle}
    (s : Chain θ P) (e : Estimates P F w)
    (p : 1 ≤ C) (b : ∀ᶠ n in atTop, Growth C (cost θ n) (w n) (w (n+1)))
    (j : ∀ x : ℝ, g (CircleKAM.point x) = CircleKAM.point ((P 0:CircleDeg1Lift) x)) :
    ∃ k : Circle ≃ₜ Circle, Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
      ∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z) := by
  obtain ⟨k,_,_,u,v,c⟩ := remark_3_11_of_chain h s e p b j
  exact ⟨k,u,v,c⟩

example (h : IsHerman θ) :
    RotationConjugate (translations θ 0) (alpha θ 0) :=
  (translations_chain h.1).linearizes h (translations_estimates h.1) (le_refl 1)
    (Eventually.of_forall (height_growth θ))
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.inverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.degreeOne
#print axioms ANNS.ChapterIII.Dynamics.Herman.circleUnit
#print axioms ANNS.ChapterIII.Dynamics.Herman.circleUnit_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.circleUnit_inverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.shiftIso
#print axioms ANNS.ChapterIII.Dynamics.Herman.shift_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.period
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.next
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.next_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.next_coord
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.next_hol
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.next_inv
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.number
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.gauss
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.uncorrect
#print axioms ANNS.ChapterIII.Dynamics.Herman.restoreIso
#print axioms ANNS.ChapterIII.Dynamics.Herman.restore_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.restore_inverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.restore_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.restore_dynamics
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.descend
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.previous
#print axioms ANNS.ChapterIII.Dynamics.Herman.inducedIso
#print axioms ANNS.ChapterIII.Dynamics.Herman.induced_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.induced_inverse
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.induced_period
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.advance
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.iff_conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnStep.rotation
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnStep.conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.ReturnStep.analytic
#print axioms ANNS.ChapterIII.Dynamics.Herman.return_step_of_relations
#print axioms ANNS.ChapterIII.Dynamics.Herman.Chain
#print axioms ANNS.ChapterIII.Dynamics.Herman.Chain.number
#print axioms ANNS.ChapterIII.Dynamics.Herman.Chain.conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.Estimates
#print axioms ANNS.ChapterIII.Dynamics.Herman.Chain.wide
#print axioms ANNS.ChapterIII.Dynamics.Herman.Chain.linearizes
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.point_fract
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_of_chain
#print axioms ANNS.ChapterIII.Dynamics.Herman.rigid
#print axioms ANNS.ChapterIII.Dynamics.Herman.rigid_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.rigid_rotation
#print axioms ANNS.ChapterIII.Dynamics.Herman.conjugate_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.rigid_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.translations
#print axioms ANNS.ChapterIII.Dynamics.Herman.complexTranslations
#print axioms ANNS.ChapterIII.Dynamics.Herman.translations_chain
#print axioms ANNS.ChapterIII.Dynamics.Herman.height_limit
#print axioms ANNS.ChapterIII.Dynamics.Herman.translations_estimates
#print axioms ANNS.ChapterIII.Dynamics.Herman.conjugacy_number
#print axioms ANNS.ChapterIII.Dynamics.Herman.HasChain
#print axioms ANNS.ChapterIII.Dynamics.Herman.hasChain_of_conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.hasChain_iff
