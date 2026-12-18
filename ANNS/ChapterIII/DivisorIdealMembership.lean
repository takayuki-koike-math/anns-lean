module

public import ANNS.ChapterIII.DivisorIdeal

/-! # ANNS III.2.65. O(−D) is the ideal of the effective Cartier divisor on all opens -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

theorem negative_test (hD : Effective D) (p : U) :
    Allows D⁻¹ s →
    ∃ b : LocalRing R p.val,
      embed _ (b * (zeroFamily hD).germ p.val) = atPoint R p s := by
  intro hs
  let u := unitOf (zero_regular hD p.val)
  have e : cl _ u = value R p.val D := (effective_at hD p.val).choose_spec
  obtain ⟨b,hb⟩ := hs p u⁻¹ (by rw [map_inv,e,map_inv])
  refine ⟨b,?_⟩
  rw [map_mul,hb,mul_assoc]
  change atPoint R p s * ((u⁻¹).val * u.val) = _
  rw [Units.inv_mul,mul_one]

theorem negative_regular (hD : Effective D) (hs : Allows D⁻¹ s) : Holomorphic s := by
  apply (holomorphic_iff _).mpr
  intro p
  obtain ⟨b,hb⟩ := negative_test hD p hs
  exact ⟨_,hb⟩

theorem in_ideal (hD : Effective D) (a : Sections R.space U) :
    incl R U a ∈ sections D⁻¹ U ↔ a ∈ (ideal hD).onOpen U := by
  rw [DefiningIdeal.onOpen_iff]
  constructor
  · intro hs p
    obtain ⟨b,hb⟩ := negative_test hD p hs
    rw [ideal_stalk,Ideal.mem_span_singleton]
    exact ⟨b,((injective _ hb).symm.trans (mul_comm _ _))⟩
  intro ha p v hv
  have hd := ha p
  rw [ideal_stalk,Ideal.mem_span_singleton] at hd
  obtain ⟨b,hb⟩ := hd
  let u := unitOf (zero_regular hD p.val)
  have e : cl _ u = value R p.val D := (effective_at hD p.val).choose_spec
  apply local_test (v := u⁻¹) (by rw [map_inv,e,hv,map_inv])
  refine ⟨b,?_⟩
  change embed _ b = embed _ (R.space.presheaf.germ U p.val p.property a) * _
  rw [hb,mul_comm _ b,map_mul,mul_assoc]
  change embed _ b = embed _ b * (u.val * (u⁻¹).val)
  rw [Units.mul_inv,mul_one]

theorem negative_iff (hD : Effective D) (s : M R U) :
    s ∈ sections D⁻¹ U ↔ ∃ a ∈ (ideal hD).onOpen U, incl R U a = s := by
  constructor
  · intro hs
    obtain ⟨a,rfl⟩ := negative_regular hD hs
    exact ⟨a,(in_ideal hD a).mp hs,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact (in_ideal hD a).mpr ha

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
