module

public import ANNSUedaBridge.CremerOpenSets

/-! # ANNS III.3.15. The actual set after removing the rational classes is a Gδ. -/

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
theorem irrational_gdelta : IsGδ {a : Angles | Aperiodic (rot a)} := by
  rw [show {a : Angles | Aperiodic (rot a)} =
      ⋂ n : ℕ, {a : Angles | rot a ^ (n+1) ≠ 1} by
    ext a
    simp only [mem_ofPred_eq,mem_iInter,Aperiodic]
    refine ⟨fun h n => h _ (Nat.succ_pos n),?_⟩
    rintro h (_|n) j
    · exact (lt_irrefl _ j).elim
    exact h n]
  exact IsGδ.iInter_of_isOpen fun n => isOpen_ne_fun (rot_cont.pow _) continuous_const

theorem cremer_gdelta (d : ℕ) (A : ℝ) : IsGδ {a : Angles | Cremer d A (rot a)} := by
  rw [cremer_levels]
  exact IsGδ.iInter fun N => IsGδ.iInter_of_isOpen (level_open d A N)

theorem parameters_gdelta (d : ℕ) (A : ℝ) : IsGδ (parameters d A) :=
  irrational_gdelta.inter (cremer_gdelta d A)
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
