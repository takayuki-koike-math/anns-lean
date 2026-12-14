module

public import ANNS.ChapterI.ExteriorFormalAdjoint

/-! # Local smoothness and pointwise densities for the exterior adjoint

These lemmas require regularity only on a chart target, not global extensions
of the connection or of either input form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.ExteriorFormalAdjoint
open ExteriorPairing BoxFormStokes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] {p q : ℕ}

local instance : NormedAddCommGroup (F →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (F →L[ℂ] ℂ) := inferInstance
local instance : NormedAddCommGroup (ConnectionForms.OneForm (Space p q) F) := inferInstance
local instance : NormedSpace ℝ (ConnectionForms.OneForm (Space p q) F) := inferInstance
local instance : NormedAddCommGroup (ConnectionForms.OneForm (Space p q) (F →L[ℂ] ℂ)) := inferInstance
local instance : NormedSpace ℝ (ConnectionForms.OneForm (Space p q) (F →L[ℂ] ℂ)) := inferInstance

variable (A : Space p q → ConnectionForms.OneForm (Space p q) F)
    (α : Space p q → Form (Space p q) F (Fin p))
    (β : Space p q → Form (Space p q) (F →L[ℂ] ℂ) (Fin q))

theorem differential_density_at {x : Space p q} (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) :
    extDeriv (fun y ↦ wedgeFinRealCLM (α y) (β y)) x (frame (p+q))=
      leftDensity A α β x+(-1 : ℂ)^p*rightDensity A α β x := by
  rw [covariantExterior_wedge A α β hα hβ]
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    reindex_apply,wedge_apply,← coefficient_eq_wedge,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rfl

omit [FiniteDimensional ℂ F] in
theorem densities_continuousOn {U : Set (Space p q)} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) (hα : ContDiffOn ℝ ∞ α U) (hβ : ContDiffOn ℝ ∞ β U) :
    ContinuousOn (leftDensity A α β) U ∧ ContinuousOn (rightDensity A α β) U := by
  have hDα := (ConnectionForms.covariantExterior_smooth _ F p hU A α hA hα).continuousOn
  let B := fun y ↦ ConnectionForms.dualOneForm (Space p q) F (A y)
  have hB : ContDiffOn ℝ ∞ B U := (ConnectionForms.dualOneForm (Space p q) F).contDiff.comp_contDiffOn hA
  have hDβ := (ConnectionForms.covariantExterior_smooth _ (F →L[ℂ] ℂ) q hU B β hB hβ).continuousOn
  exact ⟨((coefficient _).continuous.comp_continuousOn hDα).clm_apply hβ.continuousOn,
    ((coefficient _).continuous.comp_continuousOn hα.continuousOn).clm_apply hDβ⟩

end ANNS.ExteriorFormalAdjoint
