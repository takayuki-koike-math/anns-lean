module

public import ANNS.ChapterIII.TwoGenerators

/-! # ANNS III.2.74. Scaling a pair of distinct prime elements in a local domain cannot make its ideal principal. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback LocalEquation Fractions
open scoped nonZeroDivisors

variable {I : DefiningIdeal R}

open IsLocalRing

theorem nonprincipal_pair {S : Type} [CommRing S] [IsDomain S] [IsLocalRing S]
    {a b t : S} (ha : Prime a) (hb : ¬IsUnit b) (hd : ¬a ∣ b) (ht : t ≠ 0) :
    ¬ (Ideal.span ({a*t,b*t} : Set S)).IsPrincipal := by
  intro hp
  obtain ⟨c,e⟩ := (Submodule.isPrincipal_iff _).mp hp
  change Ideal.span ({a*t,b*t} : Set S) = Ideal.span {c} at e
  obtain ⟨r,s,hc⟩ := Ideal.mem_span_pair.mp (e.ge (Ideal.subset_span (mem_singleton c)))
  have h1 := Ideal.mem_span_singleton.mp (e.le (Ideal.subset_span (mem_insert (a*t) _)))
  have h2 := Ideal.mem_span_singleton.mp
    (e.le (Ideal.subset_span (mem_insert_of_mem (a*t) (mem_singleton (b*t)))))
  rw [← mul_assoc,← mul_assoc,← add_mul] at hc
  rw [← hc,mul_dvd_mul_iff_right ht] at h1 h2
  have hn : r*a+s*b ∈ maximalIdeal S :=
    add_mem (Ideal.mul_mem_left _ _ ha.not_isUnit) (Ideal.mul_mem_left _ _ hb)
  obtain ⟨z,hz⟩ := h1
  have hu := (ha.irreducible.isUnit_or_isUnit hz).resolve_left hn
  have h : a ∣ r*a+s*b := hu.dvd_mul_right.mp (dvd_of_eq hz)
  exact hd (h.trans h2)

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
