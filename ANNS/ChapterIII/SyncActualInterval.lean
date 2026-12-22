module

public import ANNS.ChapterIII.SyncCompactChanges

/-! # ANNS III.2.71–72. An exact interval factorization of the prescribed transition map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
variable {V W : Opens R.space} {x : R.space} {F : ℚ → Set R.space}

namespace OrderedBlowups

/-- Membership in the set of labels crossed when moving from B to C. -/
def betweenLabels (B C : LowerSet ℚ) (s : Set ℚ) : Set ℚ :=
  {t | t ∉ B ∧ t ∈ C ∧ t ∈ s}

theorem between_subset {s : Set ℚ} : betweenLabels B C s ⊆ s := fun _ h => h.2.2

theorem between_finite {s : Set ℚ} (b : s.Finite) :
    (betweenLabels B C s).Finite := b.subset between_subset

def inOrder (s : Set ℚ) (h : s.Finite) := h.toFinset.sort (· ≤ ·)

theorem inOrder_sorted {s : Set ℚ} (h : s.Finite) :
    (inOrder s h).SortedLT := Finset.sortedLT_sort _

theorem mem_inOrder {s : Set ℚ} (h : s.Finite) : t ∈ inOrder s h ↔ t ∈ s := by
  rw [inOrder,Finset.mem_sort,h.mem_toFinset]

theorem inOrder_length {s : Set ℚ} (h : s.Finite) :
    (inOrder s h).length = s.ncard := by
  rw [inOrder,Finset.length_sort,Set.ncard_eq_toFinset_card _ h]

variable [LocallyRingedSpace.IsOpenImmersion i.val]

/-- The real transition at two arbitrary cuts, including cuts at limits,
on any full restriction where the interval contains finitely many visible centers. -/
theorem interval (a : OrderedBlowups π Z) (b : B ≤ C)
    (d : Square i q (a.level B).proj) (e : Square d.lift p (a.map b))
    (f : (betweenLabels B C (a.active (range i.val.base))).Finite) :
    a.ChainAt i q p (inOrder _ f) := by
  obtain ⟨L,w,⟨g⟩,k⟩ := a.segment (i := i) b f.toFinset
    (fun _ => f.mem_toFinset) _ _ d
  obtain ⟨s,_⟩ := relative_square (a.proper B) (a.proper C) (a.comm b) d g
  obtain ⟨u,_,l⟩ := compare_square e s
  have h := OpenRestriction.modification e (a.modification b)
  rw [← l]
  exact k.pre_iso u h.source h.sourceReduced

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
