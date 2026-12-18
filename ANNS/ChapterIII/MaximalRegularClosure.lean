module

public import ANNS.ChapterIII.AssignedBranches
public import ANNS.ChapterIII.RegularIdentity
public import ANNS.ChapterIII.AnalyticCoverMember
public import ANNS.ChapterIII.BranchLocalFiniteness

/-! # ANNS III.2.45. Maximal irreducible subsets are exactly the regular-component closures -/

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

theorem closure_irreducible (h : IsComplexSpace R) (hp : p ∈ regularSet R) :
    Irreducible R (closure (part R p)) :=
  irreducible_closure h (part_sub R p) (part_open h p) (part_connected hp)

theorem closure_maximal (h : IsComplexSpace R) (hp : p ∈ regularSet R) :
    closure (part R p) ∈ components R univ := by
  refine ⟨⟨analytic_closure h p,closure_irreducible h hp,subset_univ _⟩,?_⟩
  intro A ha he
  have hx : p ∈ A := he (subset_closure (mem_part hp))
  exact ha.2.1.identity h ha.1 (analytic_closure h p) hx
    (((part_open h p).eventually_mem (mem_part hp)).mono fun _ hy _ ↦ subset_closure hy)

theorem maximal_closure (h : IsComplexSpace R) (ha : Z ∈ components R univ) :
    ∃ p ∈ regularSet R, closure (part R p) = Z := by
  have han (i : pieces R) : AnalyticSubset R (family R i) := by
    obtain ⟨_,p,_,rfl⟩ := i
    exact analytic_closure h p
  have hs : Z ⊆ ⋃ i, family R i := (subset_univ Z).trans (family_cover h).ge
  obtain ⟨⟨_,p,hp,rfl⟩,he⟩ := ha.1.2.1.member h ha.1.1 (family_finite h) han hs
  exact ⟨p,hp,Subset.antisymm (ha.2 (closure_maximal h hp).1 he) he⟩

theorem component_iff (h : IsComplexSpace R) :
    Z ∈ components R univ ↔ ∃ p ∈ regularSet R, closure (part R p) = Z := by
  refine ⟨maximal_closure h,?_⟩
  rintro ⟨p,hp,rfl⟩
  exact closure_maximal h hp

theorem part_in_component (h : IsComplexSpace R) (ha : Z ∈ components R univ) (hp : p ∈ Z)
    (hr : p ∈ regularSet R) : closure (part R p) = Z := by
  obtain ⟨y,_,rfl⟩ := maximal_closure h ha
  have hy : p ∈ part R y := (part_closed_in_regular h y).le ⟨hp,hr⟩
  rw [part_eq hy]

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
