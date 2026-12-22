module

public import ANNSUedaBridge.CremerRootLimit

/-! # ANNS III.3.15. The additional factor in (256) forces divergence to infinity. -/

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
theorem diophantine_growth (j : ANNS.ChapterI.Diophantine θ) (p : 2 ≤ d) (u : 1 < A) :
    Tendsto (fun n : ℕ => A^n * bound d (rot θ) n) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt u).atTop_mul_pos zero_lt_one (root_limit j p)

theorem growth_excludes (j : ANNS.ChapterI.Diophantine θ) (p : 2 ≤ d) (u : 1 < A) :
    ¬ Cremer d A (rot θ) := by
  intro t
  exact ((cremer_iff.mp t 1 zero_lt_one).and_eventually
    ((diophantine_growth j p u).eventually (eventually_ge_atTop 1))).exists.elim
    fun _ i => i.1.not_ge i.2
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
