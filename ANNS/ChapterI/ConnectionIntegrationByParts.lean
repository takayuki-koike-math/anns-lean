module

public import ANNS.ChapterI.SimplexDirectionalFTC
public import ANNS.ChapterI.DualConnectionMatrices

/-! # Covariant integration by parts in each simplex coordinate

For a primal connection matrix and its constructed negative-transpose dual,
the two derivative terms give the actual endpoint pairing on each simplex
slice. The zero-boundary formula is a local formal-adjoint identity. This is
not yet the full paired exterior-product theorem in every form degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.ConnectionForms
open SimplexCurrents

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F]

local instance instConnectionIntegrationDualGroup : NormedAddCommGroup (F →L[ℂ] ℂ) := inferInstance
local instance instConnectionIntegrationDualReal : NormedSpace ℝ (F →L[ℂ] ℂ) := inferInstance
local instance instConnectionIntegrationDualComplex : NormedSpace ℂ (F →L[ℂ] ℂ) := inferInstance

theorem covariantDerivative_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → OneForm E F) (f : E → F) {U : Set E} (hU : IsOpen U)
    (hA : ContinuousOn A U) (hf : ContDiffOn ℝ ∞ f U) (v : E) :
    ContinuousOn (fun x ↦ covariantDerivative E F A f x v) U :=
  (hf.continuousOn_fderiv_of_isOpen hU (by simp) |>.clm_apply continuousOn_const).add
    ((hA.clm_apply continuousOn_const).clm_apply hf.continuousOn)

theorem integral_pairing_covariantDerivative (n : ℕ) (i : Fin (n+1))
    (A : (Fin (n+1) → ℝ) → OneForm (Fin (n+1) → ℝ) F)
    (f : (Fin (n+1) → ℝ) → F) (ℓ : (Fin (n+1) → ℝ) → (F →L[ℂ] ℂ))
    {U : Set (Fin (n+1) → ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hℓ : ContDiffOn ℝ ∞ ℓ U) (hΔ : simplex (n+1) ⊆ U) :
    (∫ x in simplex (n+1),
      covariantDerivative _ (F →L[ℂ] ℂ) (fun y ↦ dualOneForm _ F (A y)) ℓ x (Pi.single i 1) (f x)+
        ℓ x (covariantDerivative _ F A f x (Pi.single i 1)))=
      ∫ y in simplex n,ℓ (i.insertNth (height n y) y) (f (i.insertNth (height n y) y))-
        ℓ (i.insertNth 0 y) (f (i.insertNth 0 y)) := by
  have hp : ContDiffOn ℝ ∞ (fun x ↦ ℓ x (f x)) U :=
    (((ContinuousLinearMap.restrictScalarsL ℂ F ℂ ℝ ℝ).contDiff.comp_contDiffOn hℓ).clm_apply hf)
  calc
    _=∫ x in simplex (n+1),fderiv ℝ (fun y ↦ ℓ y (f y)) x (Pi.single i 1) := by
      apply setIntegral_congr_fun (simplex_isCompact (n+1)).measurableSet
      intro x hx
      exact (pairing_leibniz _ F A f ℓ
        ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hΔ hx)))
        ((hℓ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hΔ hx))) _).symm
    _=_ := integral_coordinate_fderiv n i _ hU hp hΔ

theorem integral_covariant_integrationByParts (n : ℕ) (i : Fin (n+1))
    (A : (Fin (n+1) → ℝ) → OneForm (Fin (n+1) → ℝ) F)
    (f : (Fin (n+1) → ℝ) → F) (ℓ : (Fin (n+1) → ℝ) → (F →L[ℂ] ℂ))
    {U : Set (Fin (n+1) → ℝ)} (hU : IsOpen U) (hA : ContinuousOn A U)
    (hf : ContDiffOn ℝ ∞ f U) (hℓ : ContDiffOn ℝ ∞ ℓ U) (hΔ : simplex (n+1) ⊆ U)
    (hboundary : ∀ y ∈ simplex n,
      ℓ (i.insertNth (height n y) y) (f (i.insertNth (height n y) y))=
        ℓ (i.insertNth 0 y) (f (i.insertNth 0 y))) :
    (∫ x in simplex (n+1),ℓ x (covariantDerivative _ F A f x (Pi.single i 1)))=
      -(∫ x in simplex (n+1),
        covariantDerivative _ (F →L[ℂ] ℂ) (fun y ↦ dualOneForm _ F (A y)) ℓ x (Pi.single i 1) (f x)) := by
  have h₁ := (covariantDerivative_continuousOn A f hU hA hf (Pi.single i 1))
  have h₂ := (covariantDerivative_continuousOn (fun y ↦ dualOneForm _ F (A y)) ℓ hU
    ((dualOneForm _ F).continuous.comp_continuousOn hA) hℓ (Pi.single i 1))
  have hi₁ := ((hℓ.continuousOn.clm_apply h₁).mono hΔ).integrableOn_compact (μ := volume) (simplex_isCompact (n+1))
  have hi₂ := ((h₂.clm_apply hf.continuousOn).mono hΔ).integrableOn_compact (μ := volume) (simplex_isCompact (n+1))
  have H := integral_pairing_covariantDerivative n i A f ℓ hU hf hℓ hΔ
  rw [integral_add hi₂ hi₁] at H
  have hz : (∫ y in simplex n,ℓ (i.insertNth (height n y) y) (f (i.insertNth (height n y) y))-
      ℓ (i.insertNth 0 y) (f (i.insertNth 0 y)))=0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact sub_eq_zero.mpr (hboundary y hy)
  rw [hz] at H
  exact eq_neg_of_add_eq_zero_right H

end ANNS.ConnectionForms
