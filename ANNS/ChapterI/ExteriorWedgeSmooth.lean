module

public import ANNS.ChapterI.FiniteFormModel
public import ANNS.ChapterI.ExteriorPairingConnection

/-! # The paired wedge as a smooth bilinear map on actual form spaces

Finite-dimensional real tangent spaces and complex coefficient fibers give
continuous complex bilinearity of the existing shuffle-normalized wedge.
The derivative is computed as a form, not only on a chosen frame.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Function
open scoped ContDiff

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def wedgeLM : Form E F ι →ₗ[ℂ] Form E (F →L[ℂ] ℂ) κ →ₗ[ℂ] Form E ℂ (ι ⊕ κ) :=
  LinearMap.mk₂ ℂ wedge
    (by intro a a' b; ext v; simp [wedge_apply,← coefficient_eq_wedge])
    (by intro c a b; ext v; simp [wedge_apply,← coefficient_eq_wedge])
    (by intro a b b'; ext v; simp [wedge_apply,← coefficient_eq_wedge])
    (by intro c a b; ext v; simp [wedge_apply,← coefficient_eq_wedge])

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ F]

def wedgeCLM : Form E F ι →L[ℂ] Form E (F →L[ℂ] ℂ) κ →L[ℂ] Form E ℂ (ι ⊕ κ) := by
  letI := finiteDimensional_form (E := E) (F := F) (κ := ι)
  letI := finiteDimensional_form (E := E) (F := F →L[ℂ] ℂ) (κ := κ)
  let L : Form E F ι →ₗ[ℂ] Form E (F →L[ℂ] ℂ) κ →L[ℂ] Form E ℂ (ι ⊕ κ) :=
    { toFun a := (wedgeLM a).toContinuousLinearMap
      map_add' a a' := by
        apply ContinuousLinearMap.ext
        intro b
        exact congrArg (fun l ↦ l b) (wedgeLM.map_add a a')
      map_smul' c a := by
        apply ContinuousLinearMap.ext
        intro b
        exact congrArg (fun l ↦ l b) (wedgeLM.map_smul c a) }
  exact L.toContinuousLinearMap

theorem wedgeCLM_apply (a : Form E F ι) (b : Form E (F →L[ℂ] ℂ) κ) :
    wedgeCLM a b=wedge a b := rfl

def wedgeRealCLM : Form E F ι →L[ℝ] Form E (F →L[ℂ] ℂ) κ →L[ℝ] Form E ℂ (ι ⊕ κ) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Form E (F →L[ℂ] ℂ) κ) (Form E ℂ (ι ⊕ κ)) ℝ ℝ).comp
    ((wedgeCLM (E := E) (F := F)).restrictScalars ℝ)

theorem wedge_smooth {U : Set E} (α : E → Form E F ι)
    (β : E → Form E (F →L[ℂ] ℂ) κ) (hα : ContDiffOn ℝ ∞ α U) (hβ : ContDiffOn ℝ ∞ β U) :
    ContDiffOn ℝ ∞ (fun x ↦ wedge (α x) (β x)) U := by
  change ContDiffOn ℝ ∞ (fun x ↦ wedgeRealCLM (α x) (β x)) U
  exact ((wedgeRealCLM (E := E) (F := F)).contDiff.comp_contDiffOn hα).clm_apply hβ

theorem fderiv_wedge (α : E → Form E F ι) (β : E → Form E (F →L[ℂ] ℂ) κ)
    {x : E} (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (u : E) :
    fderiv ℝ (fun y ↦ wedge (α y) (β y)) x u=
      wedge (α x) (fderiv ℝ β x u)+wedge (fderiv ℝ α x u) (β x) := by
  have H := (wedgeRealCLM (E := E) (F := F)).hasFDerivAt_of_bilinear hα.hasFDerivAt hβ.hasFDerivAt
  exact congrArg (fun L ↦ L u) H.fderiv

end ANNS.ExteriorPairing
