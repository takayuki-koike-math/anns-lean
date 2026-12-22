module

public import ANNS.ChapterIII.IdentityIdealSquare

/-! # ANNS III.2.71–72. Gluing two unique lifts of a test morphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
open Cartier Cartier.Pullback LocalEquation Fractions
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable {I : DefiningIdeal R}

/-- It suffices to lift on the two opens and have uniqueness on the first open
after passing to smaller opens. -/
theorem lift_cover (π : G ⟶ R) (f : L ⟶ R)
    (u : T ⟶ L) (v : S ⟶ L)
    [LocallyRingedSpace.IsOpenImmersion u.val] [LocallyRingedSpace.IsOpenImmersion v.val]
    (hc : ∀ x : L.space, x ∈ range u.val.base ∨ x ∈ range v.val.base)
    (hu : ∃! g : T ⟶ G, g ≫ π = u ≫ f)
    (hv : ∃! g : S ⟶ G, g ≫ π = v ≫ f)
    (he : ∀ {C : LocRingSpC} (w : C ⟶ T), LocallyRingedSpace.IsOpenImmersion w.val →
      ∃! g : C ⟶ G, g ≫ π = w ≫ u ≫ f) :
    ∃! g : L ⟶ G, g ≫ π = f := by
  obtain ⟨a,ha,ha'⟩ := hu
  obtain ⟨d,hd,hd'⟩ := hv
  have h : ∀ {C : LocRingSpC} (r : C ⟶ T) (s : C ⟶ S),
      LocallyRingedSpace.IsOpenImmersion r.val → LocallyRingedSpace.IsOpenImmersion s.val →
      r ≫ u = s ≫ v → r ≫ a = s ≫ d := by
    intro C r s hr _ e
    refine (he r hr).unique ?_ ?_
    · rw [Category.assoc,ha]
    · rw [Category.assoc,hd,← Category.assoc,← e,Category.assoc]
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := glue u v hc a d h
  refine ⟨g,hom_ext u v hc ?_ ?_,?_⟩
  · rw [← Category.assoc,hg,ha]
  · rw [← Category.assoc,hg',hd]
  · intro z hz
    refine hom_ext u v hc ?_ ?_
    · exact (ha' _ ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) hz))).trans hg.symm
    · exact (hd' _ ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) hz))).trans hg'.symm

theorem inverse_cover (f : L ⟶ R) (i : T ⟶ R) (b : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base) (x : L.space) :
    x ∈ range (inclusion L (overlap f i)).val.base ∨
      x ∈ range (inclusion L (overlap f b)).val.base := by
  rw [OpenLift.incl_range,OpenLift.incl_range]
  exact hc (f.val.base x)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
