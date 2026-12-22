module

public import ANNS.ChapterIII.SyncFilterChanges

/-! # ANNS III.2.71–72. The sorted nontrivial labels and their cardinality -/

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

namespace OrderedBlowups

theorem sorted_filter (h : l.SortedLT) (p : ℚ → Bool) : (l.filter p).SortedLT :=
  (h.pairwise.sublist List.filter_sublist).sortedLT

/-- Labels at which the morphism really changes on the open set. -/
def changed (a : OrderedBlowups π Z) (U : Opens R.space) (c : (a.changes U).Finite) : List ℚ :=
  c.toFinset.sort (· ≤ ·)

theorem changed_sorted (c : (a.changes U).Finite) :
    (a.changed U c).SortedLT := Finset.sortedLT_sort _

theorem mem_changed (c : (a.changes U).Finite) :
    t ∈ a.changed U c ↔ t ∈ a.changes U := by
  rw [changed,Finset.mem_sort,c.mem_toFinset]

theorem length_changed (c : (a.changes U).Finite) :
    (a.changed U c).length = (a.changes U).ncard := by
  rw [changed,Finset.length_sort,Set.ncard_eq_toFinset_card _ c]

theorem filter_labels (u : range i.val.base = (U : Set R.space))
    (f : (a.active (range i.val.base)).Finite) (c : (a.changes U).Finite) :
    ((a.labels (range i.val.base) f).filter fun t => decide (t ∈ a.changes U)) =
      a.changed U c := by
  apply (sorted_filter (a.sorted f) _).eq_of_mem_iff (changed_sorted c)
  intro y
  rw [List.mem_filter,decide_eq_true_eq,mem_changed,a.mem_labels,u]
  exact and_iff_right_of_imp fun h => a.changes_subset U h

theorem changes_mono (a : OrderedBlowups π Z) {V : Opens R.space} (b : U ≤ V) :
    a.changes U ⊆ a.changes V := by
  intro t h k
  let W : Opens (a.level (LowerSet.Iio t)).obj.space :=
    preOpen (a.level (LowerSet.Iio t)).proj V
  let j := inclusion _ W
  obtain ⟨N,p,⟨e⟩⟩ := inverse_image j (a.map (Labels.adjacent t))
  have g : IsIso p := (square_iso_iff e (OpenLift.incl_range _ _)).mpr k
  obtain ⟨d⟩ := move_domain e (asIso p) (w := 𝟙 _) (Category.comp_id p).symm
  apply h
  apply iso_region d
  rw [OpenLift.incl_range]
  exact preimage_mono b

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
