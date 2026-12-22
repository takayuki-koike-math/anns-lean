import ANNSUedaBridge.HermanCircleCases

open ANNS.ChapterIII.Dynamics
variable {θ : ℝ} {g : Circle ≃ₜ Circle} {u : PreservesUnitOrientation g}

example (hi : Irrational θ) (P : Polynomial ℤ)
    (hd : P.natDegree = 2) (hz : Polynomial.aeval θ P = 0)
    (ha : Collar.RealAnalytic g u) (q : unitRotationNumber u = θ) :
    ∃ η : Circle ≃ₜ Circle, ∃ p : PreservesUnitOrientation η, Collar.RealAnalytic η p ∧
      ∀ z, g (η z) = η (Circle.exp (2 * Real.pi * θ) * z) := by
  obtain ⟨η,p,b,_,_,e⟩ := theorem_3_5 hi ⟨P,hd,hz⟩ ha q
  exact ⟨η,p,b,e⟩

example (d : ANNS.ChapterI.Diophantine θ)
    (ha : Collar.RealAnalytic g u) (q : unitRotationNumber u = θ) :
    ∃ k : Circle ≃ₜ Circle, Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
      ∀ z, g (k z) = k (Circle.exp (2 * Real.pi * θ) * z) := by
  obtain ⟨k,_,_,c,e,t⟩ := remark_3_6_analytic d ha q
  exact ⟨k,c,e,t⟩

#print axioms ANNS.ChapterIII.Dynamics.remark_3_6_analytic
#print axioms ANNS.ChapterIII.Dynamics.theorem_3_5
