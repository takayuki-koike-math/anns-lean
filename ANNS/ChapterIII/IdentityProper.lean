module

public import ANNS.ChapterIII.IdentityClosed

/-! # ANNS III.2.71–72. Properness and surjectivity of the extension -/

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
namespace Square
variable (D : Square i ρ π) (B : Square b (𝟙 L) π)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)

include D in
omit [LocallyRingedSpace.IsOpenImmersion b.val] in
theorem compact_fiber (h : IsProperMap ρ.val.base) {x : R.space}
    (hx : x ∈ range i.val.base) : IsCompact (π.val.base ⁻¹' {x}) := by
  obtain ⟨y,rfl⟩ := hx
  have e : π.val.base ⁻¹' {i.val.base y} = D.lift.val.base '' (ρ.val.base ⁻¹' {y}) := by
    ext z
    constructor
    · intro hz
      change π.val.base z = i.val.base y at hz
      obtain ⟨w,rfl⟩ := D.above ⟨y,hz.symm⟩
      rw [D.point] at hz
      exact ⟨w,(embedding i).injective hz,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact (D.point w).trans (congrArg i.val.base (show ρ.val.base w = y from hw))
  rw [e]
  exact (h.isCompact_preimage isCompact_singleton).image D.lift.val.base.hom.continuous

include D B hc in
theorem proper (h : IsProperMap ρ.val.base) : IsProperMap π.val.base := by
  have hid : IsProperMap (𝟙 L : L ⟶ L).val.base := isProperMap_id
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨π.val.base.hom.continuous,?_,?_⟩
  · intro F hf
    exact closed_cover i b hc (D.closed_image h.isClosedMap hf)
      (B.closed_image hid.isClosedMap hf)
  · intro x
    rcases hc x with hx | hx
    · exact D.compact_fiber h hx
    · exact B.compact_fiber hid hx

include D B hc in
omit [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val] in
theorem onto (h : Function.Surjective ρ.val.base) : Function.Surjective π.val.base := by
  intro x
  rcases hc x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · obtain ⟨z,rfl⟩ := h y
    exact ⟨_,D.point z⟩
  exact ⟨_,B.point y⟩

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
