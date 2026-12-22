module

public import ANNS.ChapterIII.SyncChangedSingular

/-! # ANNS III.2.71–72. A neighborhood of a compact set meeting precisely the same centers -/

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

/-- Remove in one operation all closed members of a locally finite family
which miss K. The result is still open, even when K is not compact. -/
theorem avoid_missed (F : ℚ → Set R.space) (b : LocallyFinite F)
    (e : ∀ t, IsClosed (F t)) (K : Set R.space) :
    ∃ W : Opens R.space, K ⊆ W ∧ ∀ {L : Set R.space}, L ⊆ W →
      ∀ t, (L ∩ F t).Nonempty → (K ∩ F t).Nonempty := by
  let M := {t | ¬ (K ∩ F t).Nonempty}
  have h := (b.comp_injective (Subtype.val_injective (p := (· ∈ M)))).isClosed_iUnion
    (fun t => e t.val)
  refine ⟨⟨_,h.isOpen_compl⟩,?_,?_⟩
  · intro x hx k
    obtain ⟨t,ht⟩ := mem_iUnion.mp k
    exact t.property ⟨x,hx,ht⟩
  intro L u t ht
  obtain ⟨x,hx,hf⟩ := ht
  by_contra g
  exact u hx (mem_iUnion.mpr ⟨⟨t,g⟩,hf⟩)

namespace OrderedBlowups

def meeting (a : OrderedBlowups π Z) (K : Set R.space) : Set ℚ :=
  {t | (K ∩ a.changeSupport t).Nonempty}

theorem meeting_open (a : OrderedBlowups π Z) (U : Opens R.space) :
    a.meeting U = a.changes U := Set.ext fun _ => changes_meet.symm

theorem meeting_mono (a : OrderedBlowups π Z) {L : Set R.space} (g : K ⊆ L) :
    a.meeting K ⊆ a.meeting L :=
  fun _ ⟨x,hx,h⟩ => ⟨x,g hx,h⟩

theorem meeting_subset (a : OrderedBlowups π Z) (K : Set R.space) :
    a.meeting K ⊆ a.active K :=
  fun t ⟨x,hx,h⟩ => ⟨x,hx,a.changeSupport_subset t h⟩

theorem meeting_finite (a : OrderedBlowups π Z) (c : IsCompact K) :
    (a.meeting K).Finite :=
  (a.finite _ c).subset (a.meeting_subset K)

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
