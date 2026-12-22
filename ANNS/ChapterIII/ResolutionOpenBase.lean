module

public import ANNS.ChapterIII.SeparateFiniteLocal

/-! # ANNS III.2.71–72. Base change of a proper morphism to an open subspace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction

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
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem inverse_image (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (π : G ⟶ R) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T), Nonempty (Square i ρ π) := by
  have hr : range (enter π i).val.base ⊆ range i.val.base := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let j := inclusion G (overlap π i)
  let ρ := OpenLift.factor i (enter π i) hr
  refine ⟨_,ρ,⟨j,inferInstance,(OpenLift.factor_comp i (enter π i) hr).symm,?_⟩⟩
  exact OpenLift.incl_range G _

theorem open_of_comp (u : S ⟶ T)
    (a : LocallyRingedSpace.IsOpenImmersion (u ≫ i).val) :
    LocallyRingedSpace.IsOpenImmersion u.val := by
  have h : range (u ≫ i).val.base ⊆ range i.val.base := by
    rintro _ ⟨x,rfl⟩
    exact ⟨u.val.base x,rfl⟩
  obtain ⟨l,hl,e⟩ := sub_open _ _ h
  have := OpenLift.mono i
  rwa [← (cancel_mono i).mp e]

theorem image_fiber (D : Square i ρ π) (K : Set T.space) :
    D.lift.val.base '' (ρ.val.base ⁻¹' K) = π.val.base ⁻¹' (i.val.base '' K) := by
  have e := D.preimage (i.val.base '' K)
  rwa [Set.preimage_image_eq _ (embedding i).injective,
    inter_eq_right.mpr (image_subset_range _ _)] at e

theorem proper (D : Square i ρ π) (h : IsComplexSpace R)
    (a : IsProperMap π.val.base) : IsProperMap ρ.val.base := by
  have k := space_out i h
  let := k.hausdorff
  let := remark_2_30 k
  refine (isProperMap_iff_isCompact_preimage (X := S.space) (Y := T.space)).mpr ⟨ρ.val.base.hom.continuous,?_⟩
  intro K hk
  apply (embedding D.lift).toIsEmbedding.isCompact_iff.mpr
  rw [image_fiber D]
  exact a.isCompact_preimage (hk.image (embedding i).continuous)

theorem onto (D : Square i ρ π) (a : Function.Surjective π.val.base) :
    Function.Surjective ρ.val.base := by
  intro x
  obtain ⟨y,hy⟩ := a (i.val.base x)
  obtain ⟨z,rfl⟩ := D.above ⟨x,hy.symm⟩
  exact ⟨z,(embedding i).injective ((D.point z).symm.trans hy)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction
