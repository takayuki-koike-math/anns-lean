module

public import ANNS.ChapterI.ExteriorPairingConnection
public import ANNS.ChapterI.SimplexDirectionalFTC

/-! # All-degree covariant coefficient integration by parts

The actual paired exterior coefficient satisfies integration by parts in
every simplex coordinate, for arbitrary degrees of both forms. This is the
coefficient identity; it does not yet identify the exterior formal adjoint.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.ExteriorPairing
open SimplexCurrents

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] {p k : ℕ}

local instance instExteriorPairingIntegrationDualGroup : NormedAddCommGroup (F →L[ℂ] ℂ) := inferInstance
local instance instExteriorPairingIntegrationDualReal : NormedSpace ℝ (F →L[ℂ] ℂ) := inferInstance
local instance instExteriorPairingIntegrationDualComplex : NormedSpace ℂ (F →L[ℂ] ℂ) := inferInstance

theorem covariantCoefficientDerivative_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → ConnectionForms.OneForm E F) (α : E → Form E F (Fin p))
    {U : Set E} (hU : IsOpen U) (hA : ContinuousOn A U) (hα : ContDiffOn ℝ ∞ α U) (u : E) :
    ContinuousOn (fun x ↦ covariantCoefficientDerivative A α x u) U :=
  (hα.continuousOn_fderiv_of_isOpen hU (by simp) |>.clm_apply continuousOn_const).add
    (((ConnectionForms.coefficientAction E F p).continuous.comp_continuousOn
      (hA.clm_apply continuousOn_const)).clm_apply hα.continuousOn)

theorem integral_covariantCoefficient (n : ℕ) (i : Fin (n+1))
    (v : Fin p ⊕ Fin k → (Fin (n+1) → ℝ))
    (A : (Fin (n+1) → ℝ) → ConnectionForms.OneForm (Fin (n+1) → ℝ) F)
    (α : (Fin (n+1) → ℝ) → Form (Fin (n+1) → ℝ) F (Fin p))
    (β : (Fin (n+1) → ℝ) → Form (Fin (n+1) → ℝ) (F →L[ℂ] ℂ) (Fin k))
    {U : Set (Fin (n+1) → ℝ)} (hU : IsOpen U)
    (hα : ContDiffOn ℝ ∞ α U) (hβ : ContDiffOn ℝ ∞ β U) (hΔ : simplex (n+1) ⊆ U) :
    (∫ x in simplex (n+1),
      coefficient v (covariantCoefficientDerivative A α x (Pi.single i 1)) (β x)+
        coefficient v (α x) (covariantCoefficientDerivative
          (fun y ↦ ConnectionForms.dualOneForm _ F (A y)) β x (Pi.single i 1)))=
      ∫ y in simplex n,
        coefficient v (α (i.insertNth (height n y) y)) (β (i.insertNth (height n y) y))-
          coefficient v (α (i.insertNth 0 y)) (β (i.insertNth 0 y)) := by
  calc
    _=∫ x in simplex (n+1),fderiv ℝ (fun y ↦ coefficient v (α y) (β y)) x (Pi.single i 1) := by
      apply setIntegral_congr_fun (simplex_isCompact (n+1)).measurableSet
      intro x hx
      exact (coefficient_covariant_leibniz v A α β
        ((hα.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hΔ hx)))
        ((hβ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hΔ hx))) _).symm
    _=_ := integral_coordinate_fderiv n i _ hU (coefficient_smooth v α β hα hβ) hΔ

theorem integral_covariantCoefficient_integrationByParts (n : ℕ) (i : Fin (n+1))
    (v : Fin p ⊕ Fin k → (Fin (n+1) → ℝ))
    (A : (Fin (n+1) → ℝ) → ConnectionForms.OneForm (Fin (n+1) → ℝ) F)
    (α : (Fin (n+1) → ℝ) → Form (Fin (n+1) → ℝ) F (Fin p))
    (β : (Fin (n+1) → ℝ) → Form (Fin (n+1) → ℝ) (F →L[ℂ] ℂ) (Fin k))
    {U : Set (Fin (n+1) → ℝ)} (hU : IsOpen U) (hA : ContinuousOn A U)
    (hα : ContDiffOn ℝ ∞ α U) (hβ : ContDiffOn ℝ ∞ β U) (hΔ : simplex (n+1) ⊆ U)
    (hb : ∀ y ∈ simplex n,
      coefficient v (α (i.insertNth (height n y) y)) (β (i.insertNth (height n y) y))=
        coefficient v (α (i.insertNth 0 y)) (β (i.insertNth 0 y))) :
    (∫ x in simplex (n+1),
      coefficient v (covariantCoefficientDerivative A α x (Pi.single i 1)) (β x))=
      -(∫ x in simplex (n+1),coefficient v (α x) (covariantCoefficientDerivative
        (fun y ↦ ConnectionForms.dualOneForm _ F (A y)) β x (Pi.single i 1))) := by
  have h₁ := covariantCoefficientDerivative_continuousOn A α hU hA hα (Pi.single i 1)
  have h₂ := covariantCoefficientDerivative_continuousOn
    (fun y ↦ ConnectionForms.dualOneForm _ F (A y)) β hU
    ((ConnectionForms.dualOneForm _ F).continuous.comp_continuousOn hA) hβ (Pi.single i 1)
  have hi₁ := ((((coefficient v).continuous.comp_continuousOn h₁).clm_apply
    hβ.continuousOn).mono hΔ).integrableOn_compact (μ := volume) (simplex_isCompact (n+1))
  have hi₂ := ((((coefficient v).continuous.comp_continuousOn hα.continuousOn).clm_apply
    h₂).mono hΔ).integrableOn_compact (μ := volume) (simplex_isCompact (n+1))
  have H := integral_covariantCoefficient n i v A α β hU hα hβ hΔ
  have Hsum := (integral_add hi₁ hi₂).symm.trans H
  have hz : (∫ y in simplex n,
      coefficient v (α (i.insertNth (height n y) y)) (β (i.insertNth (height n y) y))-
        coefficient v (α (i.insertNth 0 y)) (β (i.insertNth 0 y)))=0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact sub_eq_zero.mpr (hb y hy)
  rw [hz] at Hsum
  exact eq_neg_of_add_eq_zero_left Hsum

end ANNS.ExteriorPairing
