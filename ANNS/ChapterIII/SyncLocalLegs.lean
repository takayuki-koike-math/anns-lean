module

public import ANNS.ChapterIII.SyncLocalInverse

/-! # ANNS III.2.71–72. Local tests and uniqueness over the base of an ordered family -/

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

theorem InOpen.comp {v : S ⟶ (a.level B).obj} (b : a.InOpen v U) (j : G ⟶ S) :
    a.InOpen (j ≫ v) U :=
  fun x => b (j.val.base x)

theorem InOpen.transfer {v : S ⟶ (a.level B).obj} {w : S ⟶ (a.level C).obj}
    (b : a.InOpen v U) (e : w ≫ (a.level C).proj = v ≫ (a.level B).proj) :
    a.InOpen w U := by
  intro x
  rw [map_comp _ _ e]
  exact b x

theorem InOpen.interval {v : S ⟶ (a.level C).obj} (b : a.InOpen v U) (l : B ≤ C) :
    a.InOpen (v ≫ a.map l) U :=
  b.transfer (by rw [Category.assoc,a.comm])

theorem InOpen.of_interval {v : S ⟶ (a.level C).obj} {w : S ⟶ (a.level B).obj}
    (b : a.InOpen w U) {l : B ≤ C} (e : v ≫ a.map l = w) : a.InOpen v U :=
  b.transfer (by rw [← e,Category.assoc,a.comm])

theorem in_open_at (a : OrderedBlowups π Z) {B : LowerSet ℚ} (v : S ⟶ (a.level B).obj)
    {x : S.space} (hx : (a.level B).proj.val.base (v.val.base x) ∈ U) :
    ∃ (G : LocRingSpC) (j : G ⟶ S), LocallyRingedSpace.IsOpenImmersion j.val ∧
      x ∈ range j.val.base ∧ a.InOpen (j ≫ v) U :=
  ⟨_,inclusion S (preOpen (v ≫ (a.level B).proj) U),inferInstance,
    ⟨⟨x,hx⟩,rfl⟩,fun y => y.property⟩

/-- A single stable composite detects equality of two lifts near each point. -/
theorem hom_ext_at (a : OrderedBlowups π Z) {v w : S ⟶ (a.level C).obj}
    (h : ∀ U : Opens R.space, (a.changes U).Finite →
      ∃ (B : LowerSet ℚ) (l : B ≤ C), IsoOver (a.map l) (preOpen (a.level B).proj U) ∧
        v ≫ a.map l = w ≫ a.map l) : v = w := by
  apply StrictBlowup.Descent.hom_ext
  intro x
  obtain ⟨U,hx,b⟩ := a.finite_near ((a.level C).proj.val.base (v.val.base x))
  obtain ⟨B,l,z,e⟩ := h U b
  obtain ⟨G,j,hj,y,d⟩ := a.in_open_at v hx
  refine ⟨G,j,hj,y,a.transition_cancel l z ?_ d⟩
  rw [Category.assoc,e,Category.assoc]

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
