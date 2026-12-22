module

public import ANNS.ChapterIII.IdentityPointAtlas

/-! # ANNS III.2.71–72. Comparison of open squares under changes of atlas -/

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

namespace Square

theorem post_iso (D : Square i ρ π) (e : R ≅ L) :
    Nonempty (Square (i ≫ e.hom) ρ (π ≫ e.hom)) := by
  refine ⟨⟨D.lift,D.immersion,?_,?_⟩⟩
  · rw [← Category.assoc,D.comm,Category.assoc]
  · rw [D.full]
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,congrArg e.hom.val.base hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(underlyingHomeo e).injective hy⟩

theorem pre_iso (e : T ≅ L) (b : L ⟶ R) (D : Square (e.hom ≫ b) ρ π) :
    Nonempty (Square b (ρ ≫ e.hom) π) := by
  refine ⟨⟨D.lift,D.immersion,?_,?_⟩⟩
  · rw [D.comm,Category.assoc]
  · rw [D.full]
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨e.hom.val.base y,hy⟩
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (underlyingHomeo e).surjective y
      exact ⟨z,hy⟩

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
