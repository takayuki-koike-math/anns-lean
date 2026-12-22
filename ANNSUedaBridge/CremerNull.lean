module

public import ANNSUedaBridge.CremerParameterSet

/-! # ANNS III.3.15. The measure-zero conclusion on the quotient, using Exercise I.4. -/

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
theorem quotient_null {S : Set Angles} (h : MeasurableSet S)
    (v : ∀ θ : ℝ, ANNS.ChapterI.Diophantine θ → (θ:Angles) ∉ S) : volume S = 0 := by
  rw [← (AddCircle.measurePreserving_mk 1 0).measure_preimage h.nullMeasurableSet]
  refine le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans (le_of_eq ?_))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ANNS.DiophantineMeasure.ae_diophantine] with θ i
  exact v θ i

theorem parameters_null (p : 2 ≤ d) (u : 1 < A) : volume (parameters d A) = 0 :=
  quotient_null (parameters_gdelta d A).measurableSet fun _ i h => not_cremer i p u h.2
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
