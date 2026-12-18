module

public import ANNS.ChapterIII.HolomorphicUnitImage

/-! # ANNS III.2.64. Transport of total fractions, regular elements and holomorphic units under ring equivalence -/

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

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

variable {S B : Type} [CommRing S] [CommRing B] (e : S ≃+* B)

def totalEquiv : FractionRing S ≃+* FractionRing B :=
  IsLocalization.ringEquivOfRingEquiv (M := S⁰) (T := B⁰) _ _ e
    (MulEquivClass.map_nonZeroDivisors e)

theorem total_embed (a : S) : totalEquiv e (embed S a) = embed B (e a) :=
  IsLocalization.ringEquivOfRingEquiv_eq (MulEquivClass.map_nonZeroDivisors e) a

theorem regular_map {a : S} (ha : a ∈ S⁰) : e a ∈ B⁰ := by
  rw [← invertible_iff,← total_embed]
  exact (invertible_iff.mpr ha).map (totalEquiv e)

def unitTransport : (FractionRing S)ˣ →* (FractionRing B)ˣ :=
  Units.map (totalEquiv e).toMonoidHom

theorem transport_unitOf {a : S} (ha : a ∈ S⁰) :
    unitTransport e (unitOf ha) = unitOf (regular_map e ha) :=
  Units.ext (total_embed e _)

theorem transport_image (u : Sˣ) :
    unitTransport e (unitMap S u) = unitMap B (Units.map e.toMonoidHom u) :=
  Units.ext (total_embed e _)

theorem hol_transport (u : FractionRing S) :
    totalEquiv e u ∈ range (embed B) ↔ u ∈ range (embed S) := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨a,(totalEquiv e).injective ((total_embed e a).trans hb)⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,(total_embed e a).symm⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
