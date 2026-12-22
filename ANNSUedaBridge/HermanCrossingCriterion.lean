module

public import ANNSUedaBridge.HermanCrossingStep

/-! # ANNS III.3.11. A common strip threshold conditional on local period charts. -/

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

/-- Reduction of the uniform threshold criterion to the existence of
near-identity period charts at the indicated tolerance. -/
theorem remark_3_11_of_charts {ε : ℝ} (p : 0 < ε) (e : ε ≤ 1/100000) (a : HasCharts ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ (g : Circle ≃ₜ Circle)
      (V : CircleDeg1Liftˣ), (V:CircleDeg1Lift).translationNumber = Int.fract θ →
      (∀ x : ℝ, g (CircleKAM.point x) = CircleKAM.point ((V:CircleDeg1Lift) x)) →
      (AnalyticRotation g θ ↔ AtWidth θ V R) := by
  obtain ⟨_,h,b⟩ := single_of_induction p (a.induction e)
  exact remark_3_11_finite h padded_margin b
end
end ANNS.ChapterIII.Dynamics
