import ANNSUedaBridge.RationalTurns
open Set Function
open ANNS.ChapterIII ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.SingularAngle
noncomputable section
example (t : ℝ) {n : ℕ} (h : 0 < n) :
    (⇑(unitCircleHomeomorph (diffeo t)))^[n] ≠ id := no_positive_order t h

example (q : ℚ) :
    ∃ (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g),
      unitRotationNumber p = ((q : ℝ) : AddCircle (1:ℝ)) ∧ Collar.RealAnalytic g p ∧
      (∃ n : ℕ, 0 < n ∧ ∃ z, IsPeriodicPt g n z) ∧
      ∀ (β : ℝ) (k : Circle ≃ₜ Circle), ¬ Semiconj k g
        (fun z => Circle.exp (2*Real.pi*β) * z) := by
  obtain ⟨g,p,h,a,r,_,b⟩ := remark_3_11_rational q
  exact ⟨g,p,h,a,r,fun _ k => b _ k k.injective⟩

example (θ : ℝ) :
    ∃ (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g),
      unitRotationNumber p = (θ : AddCircle (1:ℝ)) ∧ Collar.RealAnalytic g p ∧
      Semiconj id g (fun z => Circle.exp (2*Real.pi*θ)*z) := remark_3_11_rigid θ
end
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.no_positive_order
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.rigid_iterate
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.rigid_periodic
#print axioms ANNS.ChapterIII.Dynamics.SingularAngle.analytic_of_units
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_rational
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_rigid
