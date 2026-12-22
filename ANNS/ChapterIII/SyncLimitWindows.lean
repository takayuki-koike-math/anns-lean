module

public import ANNS.ChapterIII.SyncFiniteIfEssential

/-! # ANNS III.2.71–72. Stationarity of arbitrary increasing and decreasing families of cuts -/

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
variable {ι : Type*} [Preorder ι] {cuts : ι → LowerSet ℚ}

namespace OrderedBlowups

theorem stable_up (a : OrderedBlowups π Z) (f : Monotone cuts) (g : (a.changes U).Finite) :
    ∀ᶠ j in (atTop : Filter ι), IsoOver (a.map (le_iSup cuts j))
      (preOpen (a.level (cuts j)).proj U) := by
  filter_upwards [Labels.upper f g] with j h
  apply a.interval_iso
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨x,y,z⟩
  exact x (h t z y)

theorem stable_down (a : OrderedBlowups π Z) (f : Antitone cuts) (g : (a.changes U).Finite) :
    ∀ᶠ j in (atTop : Filter ι), IsoOver (a.map (iInf_le cuts j))
      (preOpen (a.level (⨅ i, cuts i)).proj U) := by
  filter_upwards [Labels.lower f g] with j h
  apply a.interval_iso
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨x,y,z⟩
  exact x (h t z y)

theorem finite_near (a : OrderedBlowups π Z) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ (a.changes U).Finite := by
  let _ := remark_2_30 a.target.target
  obtain ⟨K,c,u⟩ := exists_compact_mem_nhds x
  let V : Opens R.space := ⟨interior K,isOpen_interior⟩
  exact ⟨V,mem_interior_iff_mem_nhds.mpr u,
    (a.finite K c).subset ((a.changes_subset V).trans (a.active_mono interior_subset))⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
