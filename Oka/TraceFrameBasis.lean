module

public import Oka.TraceFramePi

/-! Coordinate description of an arbitrary quotient map and its converse. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K I H L : Type} [CommRing K] [Fintype I]
variable [AddCommGroup H] [Module K H] [AddCommGroup L] [Module K L]
variable (J : Ideal K)

variable (e : (I → K) ≃ₗ[K] H) (v : H →ₗ[K] L)

theorem map_mem (z : I → K) :
    e z ∈ J • (⊤ : Submodule K H) ↔ modIdeal J I z = 0 := by
  have h : Submodule.map e.toLinearMap (J • (⊤ : Submodule K (I → K))) =
      J • (⊤ : Submodule K H) := by
    rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]
  rw [← h,kernel]
  exact ⟨fun ⟨w,t,q⟩ => e.injective q ▸ t,fun t => ⟨_,t,rfl⟩⟩

theorem coordinates_iff :
    (Function.Surjective v ∧ LinearMap.ker v = J • (⊤ : Submodule K H)) ↔
      ∃ g : (I → K ⧸ J) ≃ₗ[K] L, ∀ z, g (modIdeal J I z) = v (e z) := by
  constructor
  · rintro ⟨a,b⟩
    apply AtPoint.by_ker (modIdeal J I) (v.comp e.toLinearMap) (onto J)
      (a.comp e.surjective)
    intro z
    change _ ↔ e z ∈ LinearMap.ker v
    rw [b,map_mem]
  rintro ⟨g,t⟩
  constructor
  · intro y
    obtain ⟨s,rfl⟩ := g.surjective y
    obtain ⟨z,rfl⟩ := onto J s
    exact ⟨_,(t z).symm⟩
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [LinearMap.mem_ker,map_mem,← t,map_eq_zero_iff _ g.injective]
end Oka.Grauert.TraceFrame
