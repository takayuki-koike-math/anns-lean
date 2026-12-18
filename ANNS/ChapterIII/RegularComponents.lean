module

public import ANNS.ChapterIII.RegularBranchPiece

/-! # ANNS III.2.45. Connected components of the regular locus, open in the original space -/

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

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

def part (R : LocRingSpC) (p : R.space) :=
  connectedComponentIn (regularSet R) p

theorem mem_part (hp : p ∈ regularSet R) : p ∈ part R p :=
  mem_connectedComponentIn hp

theorem part_sub (R : LocRingSpC) (p : R.space) : part R p ⊆ regularSet R :=
  connectedComponentIn_subset _ _

theorem part_connected (hp : p ∈ regularSet R) : IsConnected (part R p) :=
  isConnected_connectedComponentIn_iff.mpr hp

theorem part_open (h : IsComplexSpace R) (p : R.space) : IsOpen (part R p) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
  have hr := part_sub R p hy
  obtain ⟨U,hu,_,hc,_⟩ := regular_neighbourhoods h (all_analytic R)
    (irreducible_at h hr) univ_mem
  rw [← whole_part h] at hc
  rw [part,connectedComponentIn_eq hy]
  exact mem_of_superset (inter_mem ((regularSet_open R).mem_nhds hr) (U.isOpen.mem_nhds hu))
    (hc.isPreconnected.subset_connectedComponentIn ⟨hr,hu⟩ inter_subset_left)

theorem part_eq {q : R.space} (h : q ∈ part R p) : part R p = part R q :=
  connectedComponentIn_eq h

theorem assign (h : E ⊆ regularSet R) (hc : IsPreconnected E)
    (he : (E ∩ part R p).Nonempty) : E ⊆ part R p := by
  obtain ⟨q,hq,hq'⟩ := he
  rw [part_eq hq']
  exact hc.subset_connectedComponentIn hq h

theorem part_closed_in_regular (h : IsComplexSpace R) (p : R.space) :
    closure (part R p) ∩ regularSet R = part R p := by
  refine Subset.antisymm (fun q hq ↦ ?_) (fun _ hy ↦ ⟨subset_closure hy,part_sub R p hy⟩)
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hq.1).and_eventually
    ((part_open h q).eventually_mem (mem_part hq.2))).exists
  rw [part_eq hy,← part_eq hy']
  exact mem_part hq.2

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
