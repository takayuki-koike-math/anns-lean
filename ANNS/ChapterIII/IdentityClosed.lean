module

public import ANNS.ChapterIII.IdentitySeparation

/-! # ANNS III.2.71–72. Closedness of an image from two local modifications -/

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

theorem interior_of_preimage (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsOpen (i.val.base ⁻¹' W)) {x : R.space} (hx : x ∈ W)
    (hx' : x ∈ range i.val.base) : W ∈ 𝓝 x := by
  obtain ⟨x,rfl⟩ := hx'
  exact mem_of_superset (((embedding i).isOpenMap _ h).mem_nhds ⟨x,hx,rfl⟩)
    (image_preimage_subset _ _)

theorem closed_cover (i : T ⟶ R) (b : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)
    (hi : IsClosed (i.val.base ⁻¹' W)) (hb : IsClosed (b.val.base ⁻¹' W)) :
    IsClosed W := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  rcases hc x with h | h
  · exact interior_of_preimage (W := Wᶜ) i hi.isOpen_compl hx h
  · exact interior_of_preimage (W := Wᶜ) b hb.isOpen_compl hx h

namespace Square

variable (D : Square i ρ π) [LocallyRingedSpace.IsOpenImmersion i.val]

theorem image (F : Set G.space) :
    i.val.base ⁻¹' (π.val.base '' F) = ρ.val.base '' (D.lift.val.base ⁻¹' F) := by
  ext x
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨z,rfl⟩ := D.above ⟨x,e.symm⟩
    rw [D.point] at e
    exact ⟨z,hy,(embedding i).injective e⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,hz,D.point z⟩

include D in
theorem closed_image (hp : IsClosedMap ρ.val.base) {F : Set G.space} (h : IsClosed F) :
    IsClosed (i.val.base ⁻¹' (π.val.base '' F)) := by
  rw [D.image]
  exact hp _ (h.preimage D.lift.val.base.hom.continuous)

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
