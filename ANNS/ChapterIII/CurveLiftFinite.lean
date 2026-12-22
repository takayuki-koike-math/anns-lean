module

public import ANNS.ChapterIII.CurveGrowthImage

/-! # ANNS III.2.71–72. Finiteness and surjectivity of intermediate lifts to a modification -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

theorem finite_lift (a : Over π A) (hf : FiniteMap f)
    (hs : Function.Surjective f.val.base) (e : u ≫ π = f) :
    FiniteMap u ∧ Function.Surjective u.val.base := by
  subst f
  let _ := a.source.hausdorff
  let _ := remark_2_30 a.source
  have hu : IsProperMap u.val.base := by
    refine (isProperMap_iff_isCompact_preimage (X := N.space) (Y := T.space)).mpr ⟨u.val.base.hom.continuous,fun K hK => ?_⟩
    have hk := hK.image π.val.base.hom.continuous
    apply (hf.1.isCompact_preimage hk).of_isClosed_subset
      (hK.isClosed.preimage u.val.base.hom.continuous)
    exact fun p hp => ⟨u.val.base p,hp,rfl⟩
  refine ⟨⟨hu,fun y => ?_⟩,fun y => ?_⟩
  · apply (hf.2 (π.val.base y)).subset
    intro p hp
    exact congrArg π.val.base (show u.val.base p = y from hp)
  · have he : π.val.base ⁻¹' Aᶜ ⊆ range u.val.base := by
      intro z hz
      obtain ⟨p,hp⟩ := hs (π.val.base z)
      exact ⟨p,(a.away.injective hz hp.symm).symm⟩
    exact closure_minimal he hu.isClosedMap.isClosed_range (a.dense y)

theorem finite_factor {B : Set T.space} (b : Over q B) (h : FiniteMap u)
    (hs : Function.Surjective v.val.base) (ev : v ≫ q = u) : FiniteMap q := by
  subst u
  refine ⟨b.proper,fun t => ((h.2 t).image v.val.base).subset ?_⟩
  intro z hz
  obtain ⟨p,rfl⟩ := hs z
  exact ⟨p,hz,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
