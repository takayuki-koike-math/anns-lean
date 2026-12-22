module

public import ANNS.ChapterIII.SyncLimitWindows

/-! # ANNS III.2.71–72. Lifting arbitrary test spaces through a stationary interval -/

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

/-- Cancellation needs no reducedness or density assumption on the test space. -/
theorem cancel_over (h : IsoOver π U) {f g : S ⟶ T} (e : f ≫ π = g ≫ π)
    (b : ∀ x : S.space, π.val.base (f.val.base x) ∈ U) : f = g := by
  obtain ⟨d⟩ := identity_restriction h
  have a : range (f ≫ π).val.base ⊆ range (inclusion R U).val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨x,rfl⟩
    exact b x
  obtain ⟨u,w⟩ := d.factor f a
  rw [e] at a
  obtain ⟨v,z⟩ := d.factor g a
  let _ := OpenLift.mono (inclusion R U)
  have k : u = v := by
    apply (cancel_mono (inclusion R U)).mp
    rw [← d.on_id,← Category.assoc,w,e,← Category.assoc,z]
  rw [← w,← z,k]

theorem lift_over (h : IsoOver π U) (f : S ⟶ R)
    (b : ∀ x : S.space, f.val.base x ∈ U) : ∃! g : S ⟶ T, g ≫ π = f := by
  obtain ⟨d⟩ := identity_restriction h
  have a : range f.val.base ⊆ range (inclusion R U).val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨x,rfl⟩
    exact b x
  let u := OpenLift.factor (inclusion R U) f a
  have w : (u ≫ d.lift) ≫ π = f := by
    rw [Category.assoc,d.on_id]
    exact OpenLift.factor_comp _ _ _
  refine ⟨_,w,fun g e => cancel_over h (e.trans w.symm) (fun x => ?_)⟩
  rw [map_comp g π e]
  exact b x

def InOpen (a : OrderedBlowups π Z) {B : LowerSet ℚ}
    (g : S ⟶ (a.level B).obj) (U : Opens R.space) : Prop :=
  ∀ x : S.space, (a.level B).proj.val.base (g.val.base x) ∈ U

theorem transition_lift (a : OrderedBlowups π Z) (l : B ≤ C)
    (h : IsoOver (a.map l) (preOpen (a.level B).proj U))
    (g : S ⟶ (a.level B).obj) (b : a.InOpen g U) :
    ∃! v : S ⟶ (a.level C).obj, v ≫ a.map l = g :=
  lift_over h g b

theorem transition_cancel (a : OrderedBlowups π Z) (l : B ≤ C)
    (h : IsoOver (a.map l) (preOpen (a.level B).proj U))
    {v w : S ⟶ (a.level C).obj} (e : v ≫ a.map l = w ≫ a.map l)
    (b : a.InOpen v U) : v = w := by
  apply cancel_over h e
  intro x
  change (a.level B).proj.val.base ((a.map l).val.base (v.val.base x)) ∈ U
  rw [map_comp _ _ (a.comm l)]
  exact b x

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
