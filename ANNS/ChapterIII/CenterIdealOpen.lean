module

public import ANNS.ChapterIII.CenterIdealResolution

/-! # ANNS III.2.71–72. Removing the proper image of the nonprincipal locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open PointPrincipal

variable {K : Set R.space}
open SurfaceDescent (bad bad_closed)

def good (I : DefiningIdeal R) (π : T ⟶ R) : Set R.space :=
  (π.val.base '' bad (extendIdeal π I))ᶜ

theorem good_open (hi : LocallyFinitelyGenerated I.asModule) (a : Stage π I.support) :
    IsOpen (good I π) :=
  (a.over.proper.isClosedMap _ (bad_closed (extend_finite π hi))).isOpen_compl

theorem test_good (h : IsComplexManifold R) (a : Stage π I.support)
    (ht : x ∈ I.support → ∃ m, Test I I.support x m) : x ∈ good I π := by
  rintro ⟨y,hy,rfl⟩
  apply hy
  by_cases he : π.val.base y ∈ I.support
  · obtain ⟨_,ha⟩ := ht he
    exact principal h a ha
  rw [DefiningIdeal.off_support _ (by rw [extend_support]; exact he)]
  infer_instance

theorem log_over_open (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (a : Stage π I.support) (i : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hv : range i.val.base ⊆ good I π) :
    ∃ (S : LocRingSpC) (u : S ⟶ L),
      Stage u (extendIdeal i I).support ∧ LogResolution (extendIdeal i I) u := by
  obtain ⟨S,q,⟨B⟩⟩ := inverse_image i π
  have b : Stage q (extendIdeal i I).support := by
    rw [extend_support]
    exact universal_stage B a.over a.smooth (universal a)
  refine ⟨S,q,b,log_of_principal (OpenRestriction.manifold i h) (extend_finite i hi) b ?_⟩
  intro z
  have hp : ((extendIdeal π I).atPoint (B.lift.val.base z)).IsPrincipal := by
    by_contra hn
    exact hv ⟨_,(B.point z).symm⟩ ⟨_,hn,rfl⟩
  obtain ⟨s,hs⟩ := (Submodule.isPrincipal_iff _).mp hp
  change (extendIdeal π I).atPoint (B.lift.val.base z) = Ideal.span {s} at hs
  rw [← B.ideal,extended_stalk,hs,Ideal.map_span,image_singleton]
  exact ⟨⟨_,rfl⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
