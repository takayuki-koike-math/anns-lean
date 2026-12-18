module

public import Oka.NormalizeConductorSquare

/-! Contravariance in the larger ring and a maximality criterion for the conductor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

namespace Conductor

theorem upper_maximal (I : Ideal S) :
    I ≤ upper R S ↔ (I : Set S) ⊆ Set.range (algebraMap R S) := by
  refine ⟨fun d _ h => upper_range _ _ (d h),?_⟩
  intro d x hx
  exact (upper_iff _ _ _).mpr fun y => d (I.mul_mem_right y hx)

theorem lower_maximal (I : Ideal R) :
    I ≤ lower R S ↔ (Ideal.map (algebraMap R S) I : Set S) ⊆ Set.range (algebraMap R S) :=
  (Ideal.map_le_iff_le_comap.symm).trans (upper_maximal _ _ _)

variable {R S} {T : Type} [CommRing T] [Algebra R T]

theorem lower_anti (e : S →ₐ[R] T) (i : Function.Injective e) :
    lower R T ≤ lower R S := by
  intro r hr
  apply (lower_iff R S r).mpr
  intro z
  obtain ⟨a,ha⟩ := (lower_iff _ _ r).mp hr (e z)
  exact ⟨a,i (by rw [map_mul,e.commutes,e.commutes,ha])⟩

theorem lower_congr (e : S ≃ₐ[R] T) : lower R S = lower R T :=
  le_antisymm (lower_anti e.symm.toAlgHom e.symm.injective) (lower_anti e.toAlgHom e.injective)

theorem lower_mem_of_denominator {d : R}
    (h : ∀ z : S, ∃ b, z * algebraMap R S d = algebraMap R S b) : d ∈ lower R S := by
  rw [lower_iff]
  intro z
  obtain ⟨b,hb⟩ := h z
  exact ⟨b,hb.symm.trans (mul_comm _ _)⟩

end Conductor
end Oka.Grauert.Normalize
