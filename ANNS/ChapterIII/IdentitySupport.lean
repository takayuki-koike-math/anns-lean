module

public import ANNS.ChapterIII.IdentitySource

/-! # ANNS III.2.71–72. Analyticity of a center supported in the chosen open -/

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

open Branches

theorem cover_complement (i : T ⟶ R) (hw : AnalyticSubset R W)
    (h : W ⊆ range i.val.base) (x : R.space) :
    x ∈ range i.val.base ∨ x ∈ range (inclusion R (outside hw)).val.base := by
  by_cases hx : x ∈ W
  · exact Or.inl (h hx)
  · exact Or.inr ⟨⟨x,hx⟩,rfl⟩

theorem analytic_cover (i : T ⟶ R) (b : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)
    (hi : AnalyticSubset T (i.val.base ⁻¹' W)) (hb : AnalyticSubset L (b.val.base ⁻¹' W)) :
    AnalyticSubset R W := by
  apply analytic_all.mpr
  intro x
  rcases hc x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact SingularLocus.open_test i (analytic_all.mp hi y)
  · exact SingularLocus.open_test b (analytic_all.mp hb y)

theorem analytic_image (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hw : AnalyticSubset R W) (h : W ⊆ range i.val.base)
    {Z : Set T.space} (hz : AnalyticSubset T Z) (hs : Z ⊆ i.val.base ⁻¹' W) :
    AnalyticSubset R (i.val.base '' Z) := by
  apply analytic_cover i _ (cover_complement i hw h)
  · rwa [Set.preimage_image_eq _ (embedding i).injective]
  · have hem : (inclusion R (outside hw)).val.base ⁻¹' (i.val.base '' Z) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨z,ha,he⟩
      apply (show (inclusion R (outside hw)).val.base y ∉ W from y.property)
      rw [← he]
      exact hs ha
    rw [hem]
    exact empty_analytic _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
