module

public import Oka.ResidueRankPoint

/-! Rank and nullity tests for linear maps over the complex numbers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.ResidueRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 114000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange
open scoped ENat
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

theorem injective_test [FiniteDimensional ℂ E] (v : E →ₗ[ℂ] F) :
    Function.Injective v ↔ Module.finrank ℂ (LinearMap.ker v) = 0 := by
  rw [← LinearMap.ker_eq_bot,Submodule.finrank_eq_zero]

theorem surjective_test [FiniteDimensional ℂ F] (v : E →ₗ[ℂ] F) {d : ℕ}
    (t : d + Module.finrank ℂ (LinearMap.range v) = Module.finrank ℂ F) :
    Function.Surjective v ↔ d = 0 := by
  rw [← LinearMap.range_eq_top]
  constructor
  · intro e
    rw [e,finrank_top] at t
    omega
  intro e
  rw [e,zero_add] at t
  exact Submodule.eq_top_of_finrank_eq t
end Oka.Grauert.AnalyticSpace.ResidueRank
