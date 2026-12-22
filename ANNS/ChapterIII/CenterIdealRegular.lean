module

public import ANNS.ChapterIII.CenterIdealOpen

/-! # ANNS III.2.71–72. Restricting the support to its regular locus -/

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

theorem shrink (i : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (W : Set L.space)
    (ho : IsOpen W) (hk : K ⊆ i.val.base '' W) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ j : R.restrict U ⟶ L,
      LocallyRingedSpace.IsOpenImmersion j.val ∧ j ≫ i = inclusion R U ∧
      range j.val.base ⊆ W := by
  let U : Opens R.space := ⟨_,(embedding i).isOpenMap W ho⟩
  obtain ⟨j,hj,e⟩ := sub_open (inclusion R U) i (by
    rw [OpenLift.incl_range]
    exact image_subset_range _ _)
  refine ⟨U,hk,j,hj,e,?_⟩
  rintro _ ⟨z,rfl⟩
  have hz : i.val.base (j.val.base z) ∈ U := by
    change (j ≫ i).val.base z ∈ U
    rw [e]
    exact z.property
  obtain ⟨w,hw,he⟩ := hz
  exact (embedding i).injective he ▸ hw

theorem open_support (hz : AnalyticSubset R Z) (hs : ∀ x ∈ K ∩ Z, ∃ n, SmoothLocus.At R Z x n) :
    ∃ U : Opens R.space, K ⊆ U ∧ Smooth (R.restrict U) ((inclusion R U).val.base ⁻¹' Z) := by
  let U : Opens R.space := ⟨_,(Reduction.singularPart_closed R Z).isOpen_compl⟩
  have he (x : R.space) : x ∈ U ↔ (x ∈ Z → ∃ n, SmoothLocus.At R Z x n) := by
    change x ∉ Reduction.singularPart R Z ↔ _
    rw [Reduction.parts hz,← SmoothLocus.regularPart_iff]
    simp
  refine ⟨U,fun x hx => (he x).mpr fun hy => hs _ ⟨hx,hy⟩,
    analytic_preimage hz _,fun p hp => ?_⟩
  obtain ⟨n,hn⟩ := (he p.val).mp p.property hp
  exact ⟨n,(SmoothLocus.open_iff (inclusion R U) Z).mp hn⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
