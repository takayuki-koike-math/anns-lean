module

public import ANNS.ChapterIII.SyncOpenIsoTest

/-! # ANNS III.2.71–72. The locus where a stage changes the space on every neighborhood -/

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

/-- Where a stage acts nontrivially in every neighborhood of the base point. -/
def changeSupport (a : OrderedBlowups π Z) (t : ℚ) : Set R.space :=
  {x | ∀ V : Opens R.space, x ∈ V → t ∈ a.changes V}

theorem off_changeSupport {x : R.space} :
    x ∉ a.changeSupport t ↔ ∃ V : Opens R.space, x ∈ V ∧ t ∉ a.changes V := by
  simp [changeSupport]

theorem changeSupport_closed (a : OrderedBlowups π Z) (t : ℚ) :
    IsClosed (a.changeSupport t) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨V,hv,h⟩ := off_changeSupport.mp hx
  exact mem_of_superset (V.isOpen.mem_nhds hv) (fun _ v => off_changeSupport.mpr ⟨V,v,h⟩)

theorem changeSupport_subset (a : OrderedBlowups π Z) (t : ℚ) :
    a.changeSupport t ⊆ a.support t := by
  intro x hx
  by_contra u
  let V : Opens R.space := ⟨_,(a.closed t).isOpen_compl⟩
  obtain ⟨y,hy,h⟩ := a.changes_subset V (hx V u)
  exact hy h

theorem changeSupport_locallyFinite (a : OrderedBlowups π Z) :
    LocallyFinite a.changeSupport := by
  intro x
  obtain ⟨V,g,k⟩ := a.locallyFinite x
  refine ⟨V,g,k.subset ?_⟩
  rintro t ⟨y,hy,h⟩
  exact ⟨y,a.changeSupport_subset t hy,h⟩

theorem no_change_near
    (h : ∀ x ∈ U, ∃ V : Opens R.space, x ∈ V ∧ t ∉ a.changes V) :
    t ∉ a.changes U := by
  intro k
  apply k
  apply iso_from_sections (a.modification _)
  intro y hy
  let u := (a.level (LowerSet.Iio t)).proj
  obtain ⟨V,hx,v⟩ := h (u.val.base y) hy
  have f : IsoOver (a.map (Labels.adjacent t)) (preOpen u V) := not_not.mp v
  obtain ⟨d⟩ := identity_restriction f
  exact ⟨_,hx,d.lift,d.on_id⟩

theorem changes_meet :
    t ∈ a.changes U ↔ ((U : Set R.space) ∩ a.changeSupport t).Nonempty := by
  constructor
  · intro h
    by_contra g
    apply no_change_near _ h
    intro x hx
    exact off_changeSupport.mp (fun v => g ⟨x,hx,v⟩)
  rintro ⟨x,hx,g⟩
  exact g U hx

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
