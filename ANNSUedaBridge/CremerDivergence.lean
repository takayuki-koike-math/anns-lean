module

public import ANNSUedaBridge.CremerMeasure
public import ANNSUedaBridge.HermanOptimal

/-! # ANNS III.3.15. The same angles in the local, global, and fixed-point criteria. -/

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
open CircleKAM Herman

theorem excludes_brjuno (p : 2 ≤ d) (u : 1 < A)
    (w : (θ:Angles) ∈ parameters d A) : Irrational θ ∧ ¬ IsBrjuno θ := by
  have j := (irrational_iff θ).mp w.1
  exact ⟨j,fun b => b.not_cremer j p u w.2⟩

theorem excludes_linearization (p : 2 ≤ d) (u : 1 < A)
    (w : (θ:Angles) ∈ parameters d A) :
    ¬ Quadratic.Linearizable θ ∧ ¬ GloballyLinearizable θ ∧
      ∀ r > 0, ¬ LocalOnStrip θ r := by
  obtain ⟨h,v⟩ := excludes_brjuno p u w
  exact ⟨fun b => v b.brjuno,fun g => v ((remark_3_11_global_iff h).mp g).2.1,
    fun _ l z => v ((remark_3_11_local_iff h l).mp z)⟩
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
