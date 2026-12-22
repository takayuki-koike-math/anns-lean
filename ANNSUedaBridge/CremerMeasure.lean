module

public import ANNSUedaBridge.CremerNull

/-! # ANNS III.3.15. The measure and category comparison, with exactly the same parameter set. -/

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
namespace CremerMeasure
open MeasureTheory ANNS.ChapterIII.SmallCycles
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {θ A B C τ α : ℝ} {d n k N j : ℕ} {a : Angles} {μ : ℂ}
theorem proposition_3_15_measure (p : 2 ≤ d) (u : 1 < A) :
    parameters d A ∈ residual Angles ∧ IsGδ (parameters d A) ∧
      Dense (parameters d A) ∧ ¬ (parameters d A).Countable ∧ volume (parameters d A) = 0 := by
  obtain ⟨h,s,t⟩ := proposition_3_15 p u
  exact ⟨h,parameters_gdelta d A,s,t,parameters_null p u⟩

theorem universal_null : volume universal = 0 := by
  apply measure_mono_null (t:=parameters 2 2) _ (parameters_null le_rfl one_lt_two)
  exact fun _ i => ⟨i.1,i.2 _ le_rfl _ one_lt_two⟩

theorem universal_measure :
    universal ∈ residual Angles ∧ Dense universal ∧ ¬ universal.Countable ∧
      volume universal = 0 :=
  ⟨universal_residual,dense_of_mem_residual universal_residual,
    universal_uncountable,universal_null⟩
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
