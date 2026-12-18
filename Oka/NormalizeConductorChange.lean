module

public import Oka.NormalizeConductorComparison

/-! Transport of both ideals and the induced residue map along a commuting pair of ring isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {P Q : Type} [CommRing P] [CommRing Q] [Algebra P Q]

namespace Conductor

structure Identification (R S P Q : Type) [CommRing R] [CommRing S] [CommRing P] [CommRing Q]
    [Algebra R S] [Algebra P Q] where
  base : R ≃+* P
  larger : S ≃+* Q
  commutes : ∀ r, larger (algebraMap R S r) = algebraMap P Q (base r)

namespace Identification
variable (e : Identification R S P Q)

theorem range (x : S) :
    x ∈ Set.range (algebraMap R S) ↔ e.larger x ∈ Set.range (algebraMap P Q) := by
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨e.base r,(e.commutes r).symm⟩
  rintro ⟨p,hp⟩
  obtain ⟨r,rfl⟩ := e.base.surjective p
  exact ⟨r,e.larger.injective ((e.commutes r).trans hp)⟩

theorem upper_ideal : upper R S = Ideal.comap e.larger.toRingHom (upper P Q) := by
  ext x
  change x ∈ upper R S ↔ e.larger x ∈ upper P Q
  rw [upper_iff,upper_iff]
  refine ⟨fun h y => ?_,fun h z => (e.range _).mpr ?_⟩
  · obtain ⟨z,rfl⟩ := e.larger.surjective y
    rw [← map_mul]
    exact (e.range _).mp (h z)
  rw [map_mul]
  exact h _

theorem lower_ideal : lower R S = Ideal.comap e.base.toRingHom (lower P Q) := by
  ext x
  change algebraMap R S x ∈ upper R S ↔ algebraMap P Q (e.base x) ∈ upper P Q
  rw [e.upper_ideal,Ideal.mem_comap]
  exact (congrArg (fun z => z ∈ upper P Q) (e.commutes x)).to_iff

include e in
theorem maximal (k : (lower P Q).IsMaximal) : (lower R S).IsMaximal := by
  rw [e.lower_ideal]
  exact Ideal.comap_isMaximal_of_surjective _ e.base.surjective

def downstairs : (R ⧸ lower R S) ≃+* (P ⧸ lower P Q) :=
  Ideal.quotientEquiv _ _ e.base (by
    rw [e.lower_ideal]
    exact (Ideal.map_comap_of_surjective e.base.toRingHom e.base.surjective _).symm)

def upstairs : (S ⧸ upper R S) ≃+* (Q ⧸ upper P Q) :=
  Ideal.quotientEquiv _ _ e.larger (by
    rw [e.upper_ideal]
    exact (Ideal.map_comap_of_surjective e.larger.toRingHom e.larger.surjective _).symm)

theorem square_commutes (r : R ⧸ lower R S) :
    e.upstairs (residue R S r) = residue P Q (e.downstairs r) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [residue_mk,upstairs,downstairs,Ideal.quotientEquiv_mk,Ideal.quotientEquiv_mk,
    residue_mk,e.commutes]

end Identification

end Conductor
end Oka.Grauert.Normalize
