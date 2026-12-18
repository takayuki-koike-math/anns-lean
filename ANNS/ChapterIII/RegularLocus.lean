module

public import ANNS.ChapterIII.ReductionOfQuotient

/-! # ANNS III.2.38. Regular and singular loci, with the canonical structure on analytic subsets -/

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

namespace Reduction

open DefiningIdeal

def regular (R : LocRingSpC) : Set R.space := {p | NonSingularAt R p}

def singular (R : LocRingSpC) : Set R.space := {p | SingularAt R p}

theorem singular_eq (R : LocRingSpC) : singular R = (regular R)ᶜ := rfl

theorem regular_open (R : LocRingSpC) : IsOpen (regular R) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨n,U,D,hp,e⟩
  exact mem_of_superset (U.isOpen.mem_nhds hp) fun q hq ↦ ⟨n,U,D,hq,e⟩

theorem singular_closed (R : LocRingSpC) : IsClosed (singular R) :=
  (regular_open R).isClosed_compl

def regularPart (R : LocRingSpC) (A : Set R.space) : Set R.space :=
  (vanishing R A).j '' regular (vanishing R A).object

def singularPart (R : LocRingSpC) (A : Set R.space) : Set R.space :=
  (vanishing R A).j '' singular (vanishing R A).object

theorem singularPart_closed (R : LocRingSpC) (A : Set R.space) :
    IsClosed (singularPart R A) :=
  (vanishing R A).inclusion_closed.isClosedMap _ (singular_closed _)

theorem parts (hA : AnalyticSubset R A) :
    singularPart R A = A \ regularPart R A := by
  have he : Set.range (vanishing R A).j = A :=
    (vanishing R A).inclusion_range.trans (support_vanishing hA)
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨he.le ⟨q,rfl⟩,?_⟩
    rintro ⟨w,hw,e⟩
    exact hq ((show w = q from Subtype.ext e) ▸ hw)
  rintro ⟨hp,hn⟩
  obtain ⟨q,rfl⟩ := he.ge hp
  exact ⟨q,fun h ↦ hn ⟨q,h,rfl⟩,rfl⟩

end Reduction

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
