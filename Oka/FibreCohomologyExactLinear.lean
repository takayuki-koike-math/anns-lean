module

public import Oka.ResidueRankLinear

/-! A rank criterion for exactness of two maps, and the dimension of the middle homology of a complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 105000
open scoped ENat
variable {E F D : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
variable [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ F]
variable (u : E →ₗ[ℂ] F) (v : F →ₗ[ℂ] D)

theorem exact_linear :
    Function.Exact u v ↔
      Module.finrank ℂ (LinearMap.range (v.comp u)) = 0 ∧
      Module.finrank ℂ (LinearMap.range u) = Module.finrank ℂ (LinearMap.ker v) := by
  have t : FiniteDimensional ℂ (LinearMap.range (v.comp u)) := by
    rw [LinearMap.range_comp]
    exact Module.Finite.map _ _
  rw [LinearMap.exact_iff,Submodule.finrank_eq_zero,LinearMap.range_eq_bot,
    ← LinearMap.range_le_ker_iff]
  exact ⟨fun e => ⟨e.ge,by rw [e]⟩,fun h => (Submodule.eq_of_le_of_finrank_eq h.1 h.2).symm⟩

theorem middle_linear (w : v.comp u = 0) :
    Module.finrank ℂ (↥(LinearMap.ker v) ⧸ (LinearMap.range u).submoduleOf (LinearMap.ker v)) +
      Module.finrank ℂ (LinearMap.range u) = Module.finrank ℂ (LinearMap.ker v) := by
  have h := (Submodule.submoduleOfEquivOfLe (LinearMap.range_le_ker_iff.mpr w)).finrank_eq
  rw [← h]
  exact Submodule.finrank_quotient_add_finrank _
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
