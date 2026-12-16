module

public import ANNS.ChapterI.FlatGaugeDifferential

/-! # ANNS II.3.65, II.3.73, II.3.83. Constant postcomposition commutes with the exterior derivative. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Rect

open ConnectionForms

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    {p : ℕ}

/-- Postcompose alternating forms by a continuous linear map, also for different fibers. -/
def action (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ)
    (L : F →L[ℂ] W) : Form E F p →L[ℂ] Form E W p :=
  LinearMap.mkContinuous
    ({ toFun := fun η ↦ (L.restrictScalars ℝ).compContinuousAlternatingMap η
       map_add' := by intro η θ; ext v; exact L.map_add (η v) (θ v)
       map_smul' := by intro c η; ext v; exact L.map_smul c (η v) } :
         Form E F p →ₗ[ℂ] Form E W p) ‖L‖
    (fun η ↦ by
      change ‖(L.restrictScalars ℝ).compContinuousAlternatingMap η‖ ≤ ‖L‖ * ‖η‖
      simpa only [ContinuousLinearMap.norm_restrictScalars] using
        ContinuousLinearMap.norm_compContinuousAlternatingMap_le (L.restrictScalars ℝ) η)

theorem action_apply (L : F →L[ℂ] W) (η : Form E F p) (v : Fin p → E) :
    action E p L η v = L (η v) := rfl

theorem extDeriv_action (L : F →L[ℂ] W) (η : E → Form E F p)
    {x : E} (hη : DifferentiableAt ℝ η x) :
    extDeriv (fun y ↦ action E p L (η y)) x = action E (p+1) L (extDeriv η x) := by
  have h (u : E) : fderiv ℝ (fun y ↦ action E p L (η y)) x u =
      action E p L (fderiv ℝ η x u) :=
    congrArg (fun T ↦ T u) (((action E p L).restrictScalars ℝ).hasFDerivAt.comp x
      hη.hasFDerivAt).fderiv
  ext v
  simp only [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    action_apply,h,map_sum,map_zsmul]

end ANNS.ChapterII.LocalDeRham.Rect
