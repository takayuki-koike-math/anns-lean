module

public import ANNS.ChapterIII.TotalEquiv
public import ANNS.ChapterIII.CartierClasses

/-! # ANNS III.2.67. Equality of fraction classes can be checked after changing the local ring by an isomorphism -/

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

variable {S B : Type} [CommRing S] [CommRing B] (e : S ≃+* B)

theorem transport_unit_range (u : (FractionRing S)ˣ) :
    unitTransport e u ∈ (unitMap B).range ↔ u ∈ (unitMap S).range := by
  rw [unitMap_iff,unitMap_iff,← map_inv]
  exact and_congr (hol_transport e u.val) (hol_transport e (u⁻¹).val)

theorem transport_eq (u v : (FractionRing S)ˣ) :
    cl B (unitTransport e u) = cl B (unitTransport e v) ↔ cl S u = cl S v := by
  rw [class_eq,class_eq,← map_div,transport_unit_range]

theorem transport_pair {a b : S} (ha : a ∈ S⁰) (hb : b ∈ S⁰)
    (u : (FractionRing S)ˣ) :
    positive (regular_map e ha) / positive (regular_map e hb) = cl B (unitTransport e u) ↔
      positive ha / positive hb = cl S u := by
  have he : unitTransport e (fraction ha hb) = fraction (regular_map e ha) (regular_map e hb) := by
    unfold fraction
    rw [map_div,transport_unitOf,transport_unitOf]
  rw [← fraction_class,← he,transport_eq,fraction_class]

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
