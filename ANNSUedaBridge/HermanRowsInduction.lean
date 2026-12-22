module

public import ANNSUedaBridge.HermanRowsCharts

/-! # ANNS III.3.11. A uniform analytic step and a common strip threshold. -/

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
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
open CircleKAM

theorem some_induction : ∃ ε : ℝ, 0 < ε ∧ CanInduce ε := by
  obtain ⟨ε,p,e,u⟩ := some_charts
  exact ⟨ε,p,u.induction e⟩

theorem uniform_step : ∃ C : ℝ, 1 ≤ C ∧
    ∀ α : ℝ, Irrational α → 0 < α → α < 1 → SingleStep padded (4*C) C α := by
  obtain ⟨_,p,u⟩ := some_induction
  exact single_of_induction p u

theorem common_threshold :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ V,
      AtWidth θ V R ↔ RotationConjugate V (alpha θ 0) := by
  obtain ⟨_,p,u⟩ := some_induction
  exact threshold_of_induction p u
end Herman
end
end ANNS.ChapterIII.Dynamics
