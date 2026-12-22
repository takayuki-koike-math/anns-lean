module

public import ANNS.ChapterIII.SyncRetainChanges

/-! # ANNS III.2.71–72. Finitely many non-isomorphisms suffice, even with infinitely many visible centers -/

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

variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem interval_of_finite_changes (a : OrderedBlowups π Z) (b : B ≤ C)
    (d : Square i q (a.level B).proj) (e : Square d.lift p (a.map b))
    (u : range i.val.base = (U : Set R.space))
    (g : (betweenLabels B C (a.changes U)).Finite) :
    a.ChainAt i q p (inOrder _ g) :=
  (a.required_segment b u g).realize b d e

theorem Segment.full (h : a.Segment i ⊥ ⊤ l) (d : Square i q π) :
    a.ChainAt i (𝟙 G) q l := by
  unfold Segment at h
  rw [a.first,a.last] at h
  obtain ⟨P,f,m,k⟩ := h G (𝟙 _) (SharedOpen.unchanged i)
  rw [Category.comp_id] at m
  obtain ⟨e,_,v⟩ := compare_square d m.some
  have b := OpenRestriction.modification d a.target
  rw [← v]
  exact k.pre_iso e b.source b.sourceReduced

theorem of_finite_changes (a : OrderedBlowups π Z)
    (u : range i.val.base = (U : Set R.space)) (g : (a.changes U).Finite)
    (d : Square i q π) : a.ChainAt i (𝟙 G) q (a.changed U g) := by
  apply Segment.full _ d
  apply a.retain bot_le u (changed_sorted g).pairwise
  · intro t ht
    exact ⟨LowerSet.notMem_bot,LowerSet.mem_top,a.changes_subset U ((mem_changed g).mp ht)⟩
  exact fun _ h => (mem_changed g).mpr h.2.2

theorem length_of_finite_changes (a : OrderedBlowups π Z)
    (u : range i.val.base = (U : Set R.space)) (g : (a.changes U).Finite)
    (d : Square i q π) : Steps q (i.val.base ⁻¹' Z) (a.changes U).ncard := by
  rw [← length_changed g]
  exact (a.of_finite_changes u g d).steps

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
