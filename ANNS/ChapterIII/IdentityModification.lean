module

public import ANNS.ChapterIII.IdentitySupport

/-! # ANNS III.2.71–72. Proper modifications extend by the identity -/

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
variable (D : Square i ρ π) (B : Square b (𝟙 L) π)
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)

include D B hc in
theorem dense (hb : range b.val.base = Wᶜ)
    (hd : Dense (ρ.val.base ⁻¹' (i.val.base ⁻¹' W)ᶜ)) :
    Dense (π.val.base ⁻¹' Wᶜ) := by
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨y,hy⟩
  rcases D.cover B hc y with ⟨x,rfl⟩ | hx
  · obtain ⟨z,hz,hw⟩ := hd.inter_open_nonempty _
      (hu.preimage D.lift.val.base.hom.continuous) ⟨x,hy⟩
    refine ⟨_,hz,?_⟩
    rw [mem_preimage,D.point]
    exact hw
  · exact ⟨y,hy,hb.le (B.full.le hx)⟩

include B in
theorem away [LocallyRingedSpace.IsOpenImmersion b.val] (hb : range b.val.base = Wᶜ) :
    Away π W := by
  refine ⟨L,B.lift,B.immersion,?_,?_⟩
  · rw [B.full,hb]
  · rw [B.on_id]
    infer_instance

include D B hc in
theorem modification [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hb : range b.val.base = Wᶜ) (a : Over ρ (i.val.base ⁻¹' W)) : Over π W :=
  ⟨D.source B hc h a.source,h,D.reduced B hc hr a.sourceReduced,hr,
    D.proper B hc a.proper,D.onto B hc a.onto,hw,D.dense B hc hb a.dense,B.away hb⟩

end Square

/-- No compactness or smoothness hypothesis on the exceptional locus, or on its fibers. -/
theorem extend_modification (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) (a : Over ρ (i.val.base ⁻¹' W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Over π W ∧ Nonempty (Square i ρ π) := by
  let b := inclusion R (outside hw)
  have hb : range b.val.base = Wᶜ := OpenLift.incl_range R (outside hw)
  obtain ⟨G,π,⟨D⟩,⟨B⟩⟩ := identity_extension i b hb a
  exact ⟨G,π,D.modification B (cover_complement i hw hs) h hr hw hb a,⟨D⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
