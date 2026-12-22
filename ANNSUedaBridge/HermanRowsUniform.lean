module

public import ANNSUedaBridge.HermanRowsLift

/-! # ANNS III.3.11. A sufficient half-width independent of the Herman number. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CircleKAM Herman

/-- One absolute half-width works for every Herman rotation number,
with no normalization of the integer part and no geometric hypothesis
on how the strip was obtained. -/
theorem remark_3_11_uniform :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ →
      ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (r : ℝ), R ≤ r →
        Wide V F θ r → RotationConjugate V θ := by
  obtain ⟨R,s,t⟩ := common_threshold
  refine ⟨R,s,fun θ h V F r j a => ?_⟩
  exact undo_normalization ((t θ h _).mp ⟨0,_,_,r,.start,j,normalize_lift a⟩)
end
end ANNS.ChapterIII.Dynamics
