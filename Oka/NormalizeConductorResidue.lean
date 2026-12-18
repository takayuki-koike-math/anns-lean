module

public import Oka.NormalizeConductorIdeal

/-! Residue rings of the conductor. Descent can be checked after reduction modulo the conductor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

namespace Conductor

/-- The closed part of the conductor square. -/
def residue : (R ⧸ lower R S) →+* (S ⧸ upper R S) :=
  Ideal.Quotient.lift (lower R S) ((Ideal.Quotient.mk _).comp (algebraMap R S))
    fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h

theorem residue_mk (r : R) :
    residue R S (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (algebraMap R S r) := rfl

theorem residue_injective : Function.Injective (residue R S) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [residue_mk,Ideal.Quotient.eq_zero_iff_mem] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

theorem lift_element (x : S) (r : R ⧸ lower R S)
    (h : Ideal.Quotient.mk _ x = residue R S r) :
    ∃ a : R, algebraMap R S a = x ∧ Ideal.Quotient.mk _ a = r := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [residue_mk,Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h
  obtain ⟨d,hd⟩ := upper_range R S h
  have t : d ∈ lower R S := by
    change algebraMap R S d ∈ upper R S
    rwa [hd]
  refine ⟨d + b,by rw [map_add,hd,sub_add_cancel],?_⟩
  rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr t,zero_add]

theorem range_iff (x : S) :
    x ∈ Set.range (algebraMap R S) ↔ Ideal.Quotient.mk _ x ∈ Set.range (residue R S) := by
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨_,residue_mk R S r⟩
  rintro ⟨r,hr⟩
  obtain ⟨a,ha,_⟩ := lift_element R S x r hr.symm
  exact ⟨a,ha⟩

theorem residue_surjective_iff :
    Function.Surjective (residue R S) ↔ Function.Surjective (algebraMap R S) := by
  refine ⟨fun h x => (range_iff R S x).mpr (h _),?_⟩
  intro h z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (range_iff R S x).mp (h x)

end Conductor
end Oka.Grauert.Normalize
