module

public import ANNS.ChapterIII.ExceptionalOrders

/-! # ANNS III.2.62. Powers of a local generator and the zero case of hypersurface multiplicity -/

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

namespace Along

open AnalyticGeometry.Codimension LocalEquation VanishingOrder
open scoped ENat

variable {F : Family R}

theorem emult_associated {S : Type} [CommRing S] {a b : S} (p : S)
    (h : Associated a b) : emultiplicity p a = emultiplicity p b :=
  ENat.eq_of_forall_natCast_le_iff fun _ ↦ by
    rw [← pow_dvd_iff_le_emultiplicity,← pow_dvd_iff_le_emultiplicity,h.dvd_iff_dvd_right]

theorem order_principal {S : Type} [CommRing S] (a b : S) :
    order (Ideal.span {a}) b = emultiplicity a b := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [le_order,Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_dvd_iff_le_emultiplicity]

theorem exponent_le (F : Family R) (hx : x ∈ A) :
    exponent A F ≤ order ((vanishing R A).atPoint x) (F.germ x) :=
  iInf₂_le x hx

theorem exponent_eq_top (ha : Hypersurface R A) :
    exponent A F = ⊤ ↔ ∀ x ∈ A, F.germ x = 0 := by
  constructor
  · intro h x hx
    let := ((corollary_2_5 ha.1).2 x).1
    have hi : (vanishing R A).atPoint x ≠ ⊤ :=
      (vanishing R A).mem_support.mp ((support_vanishing ha.2.1).ge hx)
    exact (order_top hi).mp (top_unique (h ▸ exponent_le F hx))
  intro h
  exact top_unique (le_iInf₂ fun x hx ↦ by rw [h x hx,order_zero])

theorem emult_one {S : Type} [CommRing S] {t p : S} (ht : Squarefree t)
    (hp : Prime p) (hd : p ∣ t) : emultiplicity p t = 1 := by
  have he : emultiplicity p t = ↑(1 : ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by rwa [pow_one])
      (fun h ↦ hp.not_isUnit (ht p (by simpa only [one_add_one_eq_two,pow_two] using h)))
  exact he.trans Nat.cast_one

end Along

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
