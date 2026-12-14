module

public import ANNS.ChapterI.CubeBochnerIntegral
public import ANNS.ChapterI.CubeCoordinateMeasure
public import ANNS.ChapterI.CompactPullbackContinuity

/-! # The LF cube integral in ordinary ordered coordinates

The continuous integral functional constructed by compact homotopies is the
Bochner integral of the top-form coefficient in the standard ordered basis.
Both the derivative pullback and the Lebesgue normalization are compared.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube
open ExteriorDerivative CompactFormPullback

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def standardIntegralCLM (n : ℕ) : Tests (Fin n → ℝ) F n (standardDomain n) →L[ℂ] F :=
  (Coefficients.integralCLM F n).comp
    (pullbackCLM (domain n) (standardDomain n) (coordinateEquiv n).toHomeomorph
      (coordinateEquiv n).contDiff (fun x ↦ (coordinates_mem n x).symm))

omit [CompleteSpace F] in
theorem coefficient_pullback (n : ℕ) (η : Tests (Fin n → ℝ) F n (standardDomain n))
    (x : Model n) : coefficient n
      (pullback (domain n) (standardDomain n) (coordinateEquiv n).toHomeomorph
        (coordinateEquiv n).contDiff (fun x ↦ (coordinates_mem n x).symm) η) x=
      η (coordinateEquiv n x) (Pi.basisFun ℝ (Fin n)) := by
  change (η (coordinateEquiv n x)).compContinuousLinearMap
    (fderiv ℝ (coordinateEquiv n) x) (frame n)=_
  have hd : fderiv ℝ (coordinateEquiv n) x=(coordinateEquiv n).toContinuousLinearMap :=
    (coordinateEquiv n).hasFDerivAt.fderiv
  rw [hd]
  change η (coordinateEquiv n x) (fun i ↦ coordinateEquiv n (frame n i))=_
  congr 1
  funext i
  simpa [coordinateEquiv,Pi.basisFun_apply] using coordinates_frame n i

theorem standardIntegralCLM_eq_integral (n : ℕ)
    (η : Tests (Fin n → ℝ) F n (standardDomain n)) :
    standardIntegralCLM F n η=∫ x : Fin n → ℝ,η x (Pi.basisFun ℝ (Fin n)) := by
  change Coefficients.integralCLM F n (pullback (domain n) (standardDomain n)
    (coordinateEquiv n).toHomeomorph (coordinateEquiv n).contDiff
    (fun x ↦ (coordinates_mem n x).symm) η)=_
  rw [integralCLM_eq_integral]
  simp_rw [coefficient_pullback]
  exact (coordinates_measurePreserving n).integral_comp
    (coordinateEquiv n).toHomeomorph.measurableEmbedding
    (fun x : Fin n → ℝ ↦ η x (Pi.basisFun ℝ (Fin n)))

theorem standardIntegralCLM_eq_setIntegral (n : ℕ)
    (η : Tests (Fin n → ℝ) F n (standardDomain n)) :
    standardIntegralCLM F n η=
      ∫ x in (standardDomain n : Set (Fin n → ℝ)),η x (Pi.basisFun ℝ (Fin n)) := by
  rw [standardIntegralCLM_eq_integral]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [η.zero_on_compl hx]
  rfl

def standardConstantCurrent (n : ℕ) (ℓ : StrongDual ℂ F) :
    StrongDual ℂ (Tests (Fin n → ℝ) F n (standardDomain n)) := ℓ.comp (standardIntegralCLM F n)

theorem standardConstantCurrent_apply (n : ℕ) (ℓ : StrongDual ℂ F)
    (η : Tests (Fin n → ℝ) F n (standardDomain n)) :
    standardConstantCurrent F n ℓ η=
      ℓ (∫ x in (standardDomain n : Set (Fin n → ℝ)),η x (Pi.basisFun ℝ (Fin n))) := by
  change ℓ (standardIntegralCLM F n η)=_
  rw [standardIntegralCLM_eq_setIntegral]

end ANNS.CompactCube
