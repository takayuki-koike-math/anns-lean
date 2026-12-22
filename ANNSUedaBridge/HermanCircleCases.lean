module

public import ANNS.ChapterI.Diophantine
public import ANNSUedaBridge.HermanDiophantine
public import ANNSUedaBridge.HermanGlobal

/-! # ANNS III.3.5 and the real analytic assertion of III.3.6

The arithmetic input comes from Chapter I. The analytic input is the global
sufficiency direction of III.3.11. The rotation number is taken modulo ℤ.
-/

@[expose] public section
open ANNS.ChapterI
namespace ANNS.ChapterIII.Dynamics
noncomputable section

variable {θ : ℝ} {g : Circle ≃ₜ Circle} {u : PreservesUnitOrientation g}

/-- The real analytic case of Remark III.3.6, without a smallness condition. -/
theorem remark_3_6_analytic (d : Diophantine θ) (a : Collar.RealAnalytic g u)
    (q : unitRotationNumber u = θ) :
    ∃ k : Circle ≃ₜ Circle, ∃ p : PreservesUnitOrientation k,
      Collar.RealAnalytic k p ∧ Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
      ∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z) :=
  remark_3_11_global (isHerman_of_diophantine d) a q

/-- Theorem III.3.5. An irrational real root of an integral polynomial of degree two
has the required Diophantine bound. The holomorphic extensions of the conjugacy
and its inverse are supplied as well. -/
theorem theorem_3_5 (hi : Irrational θ)
    (hq : ∃ P : Polynomial ℤ, P.natDegree = 2 ∧ Polynomial.aeval θ P = 0)
    (a : Collar.RealAnalytic g u) (q : unitRotationNumber u = θ) :
    ∃ k : Circle ≃ₜ Circle, ∃ p : PreservesUnitOrientation k,
      Collar.RealAnalytic k p ∧ Welding.HolomorphicTrace k ∧ Welding.HolomorphicTrace k.symm ∧
      ∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z) := by
  obtain ⟨P,hP,hθ⟩ := hq
  have hn : P ≠ 0 := by
    intro he
    simp [he] at hP
  exact remark_3_6_analytic (diophantine_of_algebraic_irrational hi ⟨P,hn,hθ⟩) a q

end
end ANNS.ChapterIII.Dynamics
