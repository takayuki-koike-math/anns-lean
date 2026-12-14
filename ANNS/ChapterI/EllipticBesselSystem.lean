module

public import ANNS.ChapterI.EllipticExpressionMatrix
public import ANNS.ChapterI.EllipticExpressionBessel

/-! # Composition in arbitrary rank and on arbitrary coordinate windows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}


variable {U : Set (Chart n)}

theorem bessel_system (hU : IsOpen U) (hA : SmoothCoefficients U A) (k : ℕ) :
    ∃ B : Coefficients n r (m+2*k),SmoothCoefficients U B ∧
      (∀ ψ : Fin r → Chart n → ℂ,(∀ b,ContDiff ℝ ∞ (ψ b)) → ∀ a,
        EqOn (runSystem B ψ a) (besselPower k (runSystem A ψ a)) U) ∧
      (∀ y ∈ U,∀ ξ,symbolMatrix B y (realCovector ξ) =
        besselTop ξ ^ k • symbolMatrix A y (realCovector ξ)) ∧
      ∀ y ∈ U,EllipticAt A y → EllipticAt B y := by
  let T := fun a b f ↦ besselPower k (systemEntry A a b f)
  let S := fun y ξ ↦ besselTop ξ ^ k • symbolMatrix A y (realCovector ξ)
  obtain ⟨B,hB,ht,hs⟩ := realize_entries T S
    (fun a b ↦ (hA.expression a b).bessel hU k)
  refine ⟨B,hB,?_,hs,?_⟩
  · intro ψ hψ a
    refine (ht ψ hψ a).trans ?_
    rw [show runSystem A ψ a = _ from funext (run_entries A ψ a)]
    exact (bessel_sum hU Finset.univ (fun b ↦ hA.entry_smooth hU a b (hψ b)) k).symm
  · intro y hy h ξ hξ v w he
    unfold symbol at he
    rw [hs y hy] at he
    unfold S at he
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.smul_mulVec,Matrix.smul_mulVec] at he
    exact h ξ hξ (smul_right_injective _ (pow_ne_zero _ (besselTop_ne hξ)) he)

end ANNS.EllipticLocal
