import ANNSUedaBridge.HermanFiniteCircle
open Set Filter Function
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
open ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {θ C A D B r : ℝ} {V W : CircleDeg1Liftˣ} {m n k : ℕ} {d : ℝ → ℝ → ℝ}
example (V : CircleDeg1Liftˣ) : (reverseTime V:CircleDeg1Lift).translationNumber =
    (V:CircleDeg1Lift).translationNumber := reverse_number V

example (h : Irrational θ) (a : ForwardStep V W (alpha θ n)) :
    RotationConjugate W (alpha θ (n+1)) ↔ RotationConjugate V (alpha θ n) := a.conjugate h

example {w : ℕ → ℝ} (a : Allowance C A D) (h : Irrational θ)
    (l : 4*D ≤ w m) (b : B ≤ 2*D)
    (g : ∀ n ≥ m, B ≤ w n → Growth C (cost θ n) (w n) (w (n+1))) :
    Tendsto w atTop atTop := a.diverges h l b g

example (a : Allowance C A D) (h : Irrational θ) (z : IsBrjuno θ)
    (v : 664000 ≤ A) (b : B ≤ 2*D) (o : Ready d (alpha θ m) r V) (j : 4*D ≤ r)
    (u : phi (alpha θ (m+k)) ≤ Herman.height (alpha θ m) k)
    (s : ∀ i < k, SingleStep d B C (alpha θ (m+i))) :
    RotationConjugate V (alpha θ m) := a.finish h z v b o j u s

example (p : 1 ≤ C) (q : Margin d)
    (b : ∀ θ : ℝ, Irrational θ → 0 < θ → θ < 1 → SingleStep d B C θ) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ V,
      AtWidth θ V R ↔ RotationConjugate V (alpha θ 0) := wide_criterion p q b
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.reflectLift
#print axioms ANNS.ChapterIII.Dynamics.Herman.reflection_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.reflected
#print axioms ANNS.ChapterIII.Dynamics.Herman.reflected_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.reflected_inv
#print axioms ANNS.ChapterIII.Dynamics.Herman.reverseTime
#print axioms ANNS.ChapterIII.Dynamics.Herman.reverse_apply
#print axioms ANNS.ChapterIII.Dynamics.Herman.reverse_twice
#print axioms ANNS.ChapterIII.Dynamics.Herman.reflect_power
#print axioms ANNS.ChapterIII.Dynamics.Herman.reflect_number
#print axioms ANNS.ChapterIII.Dynamics.Herman.reverse_number
#print axioms ANNS.ChapterIII.Dynamics.Herman.reflect_analytic
#print axioms ANNS.ChapterIII.Dynamics.Herman.reverse_conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.reverse_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.ForwardStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.ForwardStep.number
#print axioms ANNS.ChapterIII.Dynamics.Herman.ForwardStep.conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.inverse_iterate
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.forward
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.forward_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.forward_formula
#print axioms ANNS.ChapterIII.Dynamics.Herman.Normalizes.forward_digit
#print axioms ANNS.ChapterIII.Dynamics.Herman.Ready
#print axioms ANNS.ChapterIII.Dynamics.Herman.NextWidth
#print axioms ANNS.ChapterIII.Dynamics.Herman.SingleStep
#print axioms ANNS.ChapterIII.Dynamics.Herman.Ready.number
#print axioms ANNS.ChapterIII.Dynamics.Herman.Ready.conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.NextWidth.next
#print axioms ANNS.ChapterIII.Dynamics.Herman.budget
#print axioms ANNS.ChapterIII.Dynamics.Herman.quota
#print axioms ANNS.ChapterIII.Dynamics.Herman.Allowance.start
#print axioms ANNS.ChapterIII.Dynamics.Herman.Allowance.reserve
#print axioms ANNS.ChapterIII.Dynamics.Herman.Allowance.pass
#print axioms ANNS.ChapterIII.Dynamics.Herman.Allowance.target
#print axioms ANNS.ChapterIII.Dynamics.Herman.Allowance.diverges
#print axioms ANNS.ChapterIII.Dynamics.Herman.Allowance.advance
#print axioms ANNS.ChapterIII.Dynamics.Herman.Allowance.finish
#print axioms ANNS.ChapterIII.Dynamics.Herman.finite_threshold
#print axioms ANNS.ChapterIII.Dynamics.Herman.uniform_width
#print axioms ANNS.ChapterIII.Dynamics.Herman.Reached
#print axioms ANNS.ChapterIII.Dynamics.Herman.Reached.conjugate
#print axioms ANNS.ChapterIII.Dynamics.Herman.Reached.number
#print axioms ANNS.ChapterIII.Dynamics.Herman.Chain.reached
#print axioms ANNS.ChapterIII.Dynamics.Herman.AtWidth
#print axioms ANNS.ChapterIII.Dynamics.Herman.ready_of_wide
#print axioms ANNS.ChapterIII.Dynamics.Herman.Margin
#print axioms ANNS.ChapterIII.Dynamics.Herman.wide_entry
#print axioms ANNS.ChapterIII.Dynamics.Herman.rigid_wide
#print axioms ANNS.ChapterIII.Dynamics.Herman.reach_all_widths
#print axioms ANNS.ChapterIII.Dynamics.Herman.wide_criterion
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_finite
