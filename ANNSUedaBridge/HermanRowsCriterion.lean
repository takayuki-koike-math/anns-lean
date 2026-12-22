module

public import ANNSUedaBridge.HermanRowsInduction

/-! # ANNS III.3.11. Characterization by attainment of one common strip width. -/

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

/-- A threshold independent of the Herman number. Reaching that
threshold from a given analytic circle diffeomorphism is a separate step. -/
theorem remark_3_11_threshold :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ (g : Circle ≃ₜ Circle)
      (V : CircleDeg1Liftˣ), (V:CircleDeg1Lift).translationNumber = Int.fract θ →
      (∀ x : ℝ, g (CircleKAM.point x) = CircleKAM.point ((V:CircleDeg1Lift) x)) →
      (AnalyticRotation g θ ↔ AtWidth θ V R) := by
  obtain ⟨_,p,e,a⟩ := some_charts
  exact remark_3_11_of_charts p e a
end
end ANNS.ChapterIII.Dynamics
