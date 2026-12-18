module

public import ANNS.ChapterIII.ClosedUniversal
public import ANNS.ChapterIII.LocalEquations

/-! # ANNS III.2.31. Closed models given by a finite family of global equations -/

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

namespace DefiningIdeal

variable (J : DefiningIdeal R)

open Oka.Grauert.Uniformity

abbrev unitSections (R : LocRingSpC) := SheafOfModules.unit (structureSheaf R)

abbrev asSections (s : Fin n → Sections R.space ⊤) : Fin n → Sec (unitSections R) ⊤ := s

def generated (s : Fin n → Sections R.space ⊤) : DefiningIdeal R :=
  ⟨hull (asSections (R := R) s)⟩

variable (s : Fin n → Sections R.space ⊤)

theorem generated_coherent (h : CoherentRing (structureSheaf R)) :
    (generated (R := R) s).IsCoherent :=
  coherent_family h (asSections (R := R) s)

theorem generated_germs (p : R.space) :
    (generated (R := R) s).atPoint p =
      Ideal.span (Set.range fun i ↦ R.space.presheaf.germ ⊤ p trivial (s i)) :=
  (generated (R := R) s).atPoint_span (generator (asSections (R := R) s))
    (span_generators (asSections (R := R) s)) trivial

theorem generated_support (p : R.space) :
    p ∈ (generated (R := R) s).support ↔ ∀ i, R.value (U := ⊤) ⟨p,trivial⟩ (s i) = 0 :=
  (generated (R := R) s).support_eqns (generator (asSections (R := R) s))
    (span_generators (asSections (R := R) s)) ⟨p,trivial⟩

theorem generated_member (i : Fin n) : s i ∈ (generated (R := R) s).onOpen ⊤ :=
  (generator (asSections (R := R) s) i).property

theorem generated_onOpen_iff (t : Sections R.space U) :
    t ∈ (generated (R := R) s).onOpen U ↔ ∀ p : U,
      R.space.presheaf.germ U p.val p.property t ∈
        Ideal.span (Set.range fun i ↦ R.space.presheaf.germ ⊤ p.val trivial (s i)) := by
  rw [onOpen_iff]
  simp only [generated_germs]

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
