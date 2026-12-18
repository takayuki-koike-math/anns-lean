module

public import Oka.ChangeScalarsTensor

/-! Relation with the map of quotient rings in mathlib. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ChangeScalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
variable [Module R M] [Module S N] [Module R P] [Module S Q]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)
open scoped TensorProduct

variable {I : Ideal R} {J : Ideal S} (e : I ≤ Ideal.comap φ J)

theorem quotient_iff :
    QuotientTest φ I J ↔ Function.Bijective (Ideal.quotientMap J φ e) := by
  constructor
  · intro h
    constructor
    · intro x y a
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.quotientMap_mk,Ideal.quotientMap_mk,Ideal.Quotient.eq] at a
      rw [Ideal.Quotient.eq]
      exact h.reflect _ (by rw [map_sub]; exact a)
    · intro s
      obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective s
      obtain ⟨r,hr⟩ := h.onto s
      exact ⟨Ideal.Quotient.mk I r,(Ideal.Quotient.eq.mpr hr).symm⟩
  · intro h
    constructor
    · intro s
      obtain ⟨z,ez⟩ := h.2 (Ideal.Quotient.mk J s)
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨z,Ideal.Quotient.eq.mp ez.symm⟩
    · intro r hr
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply h.1
      rw [map_zero,Ideal.quotientMap_mk,Ideal.Quotient.eq_zero_iff_mem]
      exact hr
end Oka.Grauert.ChangeScalars
