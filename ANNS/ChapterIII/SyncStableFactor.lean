module

public import ANNS.ChapterIII.SyncCompactWindow

/-! # ANNS III.2.71–72. The same two sorted decompositions for all sufficiently small neighborhoods -/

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

theorem meeting_iff :
    t ∈ a.meeting K ↔ ∀ V : Opens R.space, K ⊆ V → t ∈ a.changes V := by
  constructor
  · rintro ⟨x,hx,h⟩ V k
    exact h V (k hx)
  intro h
  by_contra f
  let V : Opens R.space := ⟨_,(a.changeSupport_closed t).isOpen_compl⟩
  have b : K ⊆ V := fun x hx g => f ⟨x,hx,g⟩
  obtain ⟨x,hx,h⟩ := changes_meet.mp (h V b)
  exact hx h

def retained (a : OrderedBlowups π Z) (K : Set R.space) (c : IsCompact K) : List ℚ :=
  (a.meeting_finite c).toFinset.sort (· ≤ ·)

theorem retained_sorted (a : OrderedBlowups π Z) (c : IsCompact K) :
    (a.retained K c).SortedLT := Finset.sortedLT_sort _

theorem mem_retained (c : IsCompact K) :
    t ∈ a.retained K c ↔ t ∈ a.meeting K := by
  rw [retained,Finset.mem_sort,(a.meeting_finite c).mem_toFinset]

theorem retained_length (a : OrderedBlowups π Z) (c : IsCompact K) :
    (a.retained K c).length = (a.meeting K).ncard := by
  rw [retained,Finset.length_sort,Set.ncard_eq_toFinset_card _ (a.meeting_finite c)]

/-- One pair of lists, indexed only by the original compact, works on
every intermediate open neighborhood and for every choice of pullback. -/
theorem Stable.factor (b : a.Stable K U) (c : IsCompact K)
    [LocallyRingedSpace.IsOpenImmersion i.val] (d : Square i q π)
    (k : K ⊆ range i.val.base) (u : range i.val.base ⊆ (U : Set R.space)) :
    a.ChainAt i (𝟙 G) q (a.labels K (a.finite K c)) ∧
    a.ChainAt i (𝟙 G) q (a.retained K c) := by
  let V : Opens R.space := ⟨_,(embedding i).isOpen_range⟩
  have e : range i.val.base = (V : Set R.space) := rfl
  have h := b.visible (V := V) k u
  have l := b.changes (V := V) k u
  have f : (a.active (range i.val.base)).Finite := (a.finite K c).subset h.le
  have m : (a.changes V).Finite := (a.meeting_finite c).subset l.le
  constructor
  · have g := a.decomposition d f
    have j := (a.sorted f).eq_of_mem_iff (a.sorted (K := K) (a.finite K c)) (fun t => by
      rw [a.mem_labels,a.mem_labels,e,h])
    rwa [j] at g
  have g := chain_of_changes d e f m
  have j := (changed_sorted m).eq_of_mem_iff (a.retained_sorted c) (fun t => by
    rw [mem_changed,mem_retained,l])
  rwa [j] at g

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
