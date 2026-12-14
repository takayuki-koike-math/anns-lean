module

public import ANNS.ChapterI.OrientedAtlasChanges
public import ANNS.ChapterI.FormIntegralChangeOfVariables

/-! # Actual vector-valued form pairings supply globally integrable top coefficients

The determinant rule is derived from the actual exterior product, derivative
pullback and inverse dual-frame action. Local integrability follows from L1
coefficients and continuous test coefficients. No pairing or Jacobian rule is
accepted as an external theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory
open scoped ENNReal

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis (ι ⊕ κ) ℝ E)

theorem wedge_framed_pullback_coefficient (A : F ≃L[ℂ] F) (L : E →L[ℝ] E)
    (α : Form E F ι) (η : Form E (F →L[ℂ] ℂ) κ) :
    wedgeAlgebraic
      ((A.toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap
        (α.compContinuousLinearMap L))
      (((dualChange A).restrictScalars ℝ).compContinuousAlternatingMap
        (η.compContinuousLinearMap L)) b = L.det • wedgeAlgebraic α η b := by
  rw [wedge_frame_change,wedge_pullback]
  exact OrientedTopForm.pullback_coefficient b (wedgeAlgebraic α η) L.toLinearMap

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E)

theorem locallyIntegrableOn_wedge {U : Set E} (hU : IsOpen U)
    (α : E → Form E F ι) (η : E → Form E (F →L[ℂ] ℂ) κ)
    (hα : LocallyIntegrableOn α U μ) (hη : ContinuousOn η U) :
    LocallyIntegrableOn (fun x ↦ wedgeAlgebraic (α x) (η x) b) U μ := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have hαK : MemLp α 1 (μ.restrict K) :=
    memLp_one_iff_integrable.mpr (hα.integrableOn_compact_subset hKU hK)
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (hη.mono hKU)
  have hηK : MemLp η ∞ (μ.restrict K) := memLp_top_of_bound
    ((hη.mono hKU).aestronglyMeasurable hK.measurableSet) D
    (ae_restrict_of_forall_mem hK.measurableSet hD)
  have h := memLp_one_iff_integrable.mp ((coefficient b).flip.memLp_of_bilin 1 hηK hαK)
  simpa only [IntegrableOn,← coefficient_eq_wedge,ContinuousLinearMap.flip_apply] using h

end ANNS.ExteriorPairing
