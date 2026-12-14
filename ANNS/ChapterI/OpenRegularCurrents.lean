module

public import ANNS.ChapterI.OpenRegularCurrentStokes
public import ANNS.ChapterI.EuclideanCurrentDifferential

/-! # The actual integration map from open-domain forms to LF currents

This is linear in the primal form and intertwines the exterior derivative
with the signed transpose, with only compact support of the dual test.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.OpenEuclideanForms
open ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {p q : ℕ} (U : Opens E) (b : Module.Basis (Fin p ⊕ Fin q) ℝ E)

def regularCurrent (α : Space (F := F) U p) :
    StrongDual ℂ (CompactDeRham.Space (F := F →L[ℂ] ℂ) U q) :=
  ExteriorPairing.formCurrent b μ U α
    ((smooth U α).continuousOn.locallyIntegrableOn U.isOpen.measurableSet)

omit [FiniteDimensional ℂ F] in
theorem regularCurrent_apply (α : Space (F := F) U p)
    (β : CompactDeRham.Space (F := F →L[ℂ] ℂ) U q) :
    regularCurrent μ U b α β=∫ x,wedgeAlgebraic (α x) (β x) b ∂μ :=
  ExteriorPairing.formCurrent_apply b μ U α _ β

def regularCurrentLM : Space (F := F) U p →ₗ[ℂ]
    StrongDual ℂ (CompactDeRham.Space (F := F →L[ℂ] ℂ) U q) where
  toFun := regularCurrent μ U b
  map_add' α β := ExteriorPairing.formCurrent_add b μ U
    ((smooth U α).continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
    ((smooth U β).continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
  map_smul' z α := ExteriorPairing.formCurrent_smul b μ U z
    ((smooth U α).continuousOn.locallyIntegrableOn U.isOpen.measurableSet)

end ANNS.OpenEuclideanForms

namespace ANNS.OpenEuclideanForms

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] {p q : ℕ}
    (U : Opens (ExteriorFormalAdjoint.Space p q))

theorem regularCurrent_d (α : Space (F := F) U p) :
    ExteriorDerivative.currentD (ExteriorFormalAdjoint.Space p q) (F →L[ℂ] ℂ) q p U
      (regularCurrent volume U (BundleConnection.rightBasis p q) α)=
        regularCurrent volume U (BundleConnection.leftBasis p q) (d U α) := by
  apply ContinuousLinearMap.ext
  intro β
  rw [ExteriorDerivative.currentD_apply,regularCurrent_apply,regularCurrent_apply]
  exact (integral_wedge_stokes U α β).symm

end ANNS.OpenEuclideanForms
