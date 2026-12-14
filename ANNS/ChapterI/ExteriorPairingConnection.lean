module

public import ANNS.ChapterI.ExteriorPairing
public import ANNS.ChapterI.ConnectionGaugeCalculus
public import Mathlib.Tactic.LinearCombination

/-! # The paired exterior product under covariant coefficient differentiation

In arbitrary form degrees, the negative-transpose connection cancels from
the actual shuffle-normalized exterior pairing. Differentiating that pairing
gives the covariant coefficient Leibniz rule on every fixed frame. Alternating
this rule into the full exterior-derivative Leibniz rule is a separate step.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Function
open scoped ContDiff

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {p k : ℕ}

local instance instExteriorPairingConnectionDualGroup : NormedAddCommGroup (F →L[ℂ] ℂ) := inferInstance
local instance instExteriorPairingConnectionDualReal : NormedSpace ℝ (F →L[ℂ] ℂ) := inferInstance
local instance instExteriorPairingConnectionDualComplex : NormedSpace ℂ (F →L[ℂ] ℂ) := inferInstance

def realCoefficient (v : Fin p ⊕ Fin k → E) :
    Form E F (Fin p) →L[ℝ] Form E (F →L[ℂ] ℂ) (Fin k) →L[ℝ] ℂ :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Form E (F →L[ℂ] ℂ) (Fin k)) ℂ ℝ ℝ).comp
    ((coefficient v).restrictScalars ℝ)

theorem coefficient_smooth {U : Set E} (v : Fin p ⊕ Fin k → E)
    (α : E → Form E F (Fin p)) (β : E → Form E (F →L[ℂ] ℂ) (Fin k))
    (hα : ContDiffOn ℝ ∞ α U) (hβ : ContDiffOn ℝ ∞ β U) :
    ContDiffOn ℝ ∞ (fun x ↦ coefficient v (α x) (β x)) U := by
  change ContDiffOn ℝ ∞ (fun x ↦ realCoefficient (F := F) v (α x) (β x)) U
  exact ((realCoefficient (F := F) v).contDiff.comp_contDiffOn hα).clm_apply hβ

theorem fderiv_coefficient (v : Fin p ⊕ Fin k → E)
    (α : E → Form E F (Fin p)) (β : E → Form E (F →L[ℂ] ℂ) (Fin k))
    {x : E} (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (u : E) :
    fderiv ℝ (fun y ↦ coefficient v (α y) (β y)) x u=
      coefficient v (α x) (fderiv ℝ β x u)+coefficient v (fderiv ℝ α x u) (β x) := by
  have H := (realCoefficient v).hasFDerivAt_of_bilinear hα.hasFDerivAt hβ.hasFDerivAt
  exact congrArg (fun L ↦ L u) H.fderiv

theorem coefficient_connection_cancellation (v : Fin p ⊕ Fin k → E) (L : F →L[ℂ] F)
    (α : Form E F (Fin p)) (β : Form E (F →L[ℂ] ℂ) (Fin k)) :
    coefficient v (ConnectionForms.coefficientAction E F p L α) β+
      coefficient v α (ConnectionForms.coefficientAction E (F →L[ℂ] ℂ) k
        (ConnectionForms.dualMatrix F L) β)=0 := by
  simp only [coefficient,sum_apply,smul_apply,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.apply_apply,evaluate]
  change (∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin k),Equiv.Perm.sign σ.out •
      β (fun j ↦ v (σ.out (Sum.inr j))) (L (α (fun i ↦ v (σ.out (Sum.inl i))))))+
    (∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin k),Equiv.Perm.sign σ.out •
      -β (fun j ↦ v (σ.out (Sum.inr j))) (L (α (fun i ↦ v (σ.out (Sum.inl i))))))=0
  simp only [smul_neg,Finset.sum_neg_distrib,add_neg_cancel]

def covariantCoefficientDerivative (A : E → ConnectionForms.OneForm E F)
    (α : E → Form E F (Fin p)) (x u : E) : Form E F (Fin p) :=
  fderiv ℝ α x u+ConnectionForms.coefficientAction E F p (A x u) (α x)

theorem coefficient_covariant_leibniz (v : Fin p ⊕ Fin k → E)
    (A : E → ConnectionForms.OneForm E F)
    (α : E → Form E F (Fin p)) (β : E → Form E (F →L[ℂ] ℂ) (Fin k))
    {x : E} (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (u : E) :
    fderiv ℝ (fun y ↦ coefficient v (α y) (β y)) x u=
      coefficient v (covariantCoefficientDerivative A α x u) (β x)+
        coefficient v (α x) (covariantCoefficientDerivative
          (fun y ↦ ConnectionForms.dualOneForm E F (A y)) β x u) := by
  rw [fderiv_coefficient v α β hα hβ u]
  simp only [covariantCoefficientDerivative,map_add,add_apply]
  have H := coefficient_connection_cancellation v (A x u) (α x) (β x)
  change coefficient v (ConnectionForms.coefficientAction E F p (A x u) (α x)) (β x)+
    coefficient v (α x) (ConnectionForms.coefficientAction E (F →L[ℂ] ℂ) k
      (ConnectionForms.dualOneForm E F (A x) u) (β x))=0 at H
  linear_combination -H

end ANNS.ExteriorPairing
