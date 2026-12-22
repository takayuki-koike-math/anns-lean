module

public import ANNS.ChapterIII.SurfaceContactIntersection

/-! # ANNS III.2.71–72. Transport of contact bounds off the centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension
variable {K : Set R.space}

variable {D : Set R.space}

theorem meet_away (b : Over π D) (hw : AnalyticSubset R W)
    (he : AnalyticSubset R E) (hy : π.val.base y ∉ D) :
    meetIdeal T (strict π D W) (π.val.base ⁻¹' E) y =
      Ideal.map (sharp π y) (meetIdeal R W E (π.val.base y)) := by
  rw [meetIdeal,meetIdeal,strict_away b hw hy,
    preimage_bijective b.target b.source he (b.away.stalk hy),Ideal.map_sup]

theorem TransverseAt.away (b : Over π D) (hw : AnalyticSubset R W)
    (he : AnalyticSubset R E) (hy : π.val.base y ∉ D)
    (ht : TransverseAt R W E (π.val.base y)) :
    TransverseAt T (strict π D W) (π.val.base ⁻¹' E) y := by
  rw [TransverseAt,meet_away b hw he hy,← map_maximalIdeal_of_surjective _ (b.away.stalk hy).2]
  exact Ideal.map_mono ht

theorem IsolatedMeet.away (b : Over π D) (hw : AnalyticSubset R W)
    (he : AnalyticSubset R E) (hy : π.val.base y ∉ D)
    (hi : IsolatedMeet R W E (π.val.base y)) :
    IsolatedMeet T (strict π D W) (π.val.base ⁻¹' E) y := by
  rw [IsolatedMeet,meet_away b hw he hy,← map_maximalIdeal_of_surjective _ (b.away.stalk hy).2]
  exact (Ideal.map_mono hi).trans (Ideal.map_radical_le _)

theorem contact_away (b : Over π D) (hw : AnalyticSubset R W)
    (he : AnalyticSubset R E) (hy : π.val.base y ∉ D) :
    contactAt T (strict π D W) (π.val.base ⁻¹' E) y ≤ contactAt R W E (π.val.base y) := by
  rw [contactAt,meet_away b hw he hy,preimage_bijective b.target b.source he (b.away.stalk hy)]
  exact contact_map _ (b.away.stalk hy).2 _ _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
