module

public import ANNS.ChapterIII.SurfaceBoundaryControl

/-! # ANNS III.2.71–72. Decrease of the marked set for a fixed contact bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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

namespace SurfacePair

variable (a : SurfacePair R W E K) (hb : ContactBound R W E K (n+1))
    (hx : x ∈ aboveContact R W E K n) (hp : a.curve.1.chart.dimension x = 1+1)

include hb hx in
theorem above (z : (blowup a.curve.1 hp).space)
    (hz : (blowdown a.curve.1 hp).val.base z = x)
    (ht : ¬ TransverseAt (blowup a.curve.1 hp) (strict (blowdown a.curve.1 hp) {x} W)
      ((blowdown a.curve.1 hp).val.base ⁻¹' E) z) :
    contactAt (blowup a.curve.1 hp) (strict (blowdown a.curve.1 hp) {x} W)
      ((blowdown a.curve.1 hp).val.base ⁻¹' E) z ≤ (n : ℕ∞) := by
  have hm := a.at_meet hx.2.1
  have he := (contact_above a.curve.1 hp a.curve.2.1 hm.1 z hz a.boundary.1.1 hm.2
    (a.linear x hx.1) (a.isolated x hx.1) ht).trans (hb x hx.1 hx.2.1)
  rw [Nat.cast_add,Nat.cast_one] at he
  exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp he

include hb hx in
theorem update :
    ContactBound (blowup a.curve.1 hp) (strict (blowdown a.curve.1 hp) {x} W)
      ((blowdown a.curve.1 hp).val.base ⁻¹' E)
      ((blowdown a.curve.1 hp).val.base ⁻¹' K) (n+1) := by
  intro z hz ht
  by_cases he : (blowdown a.curve.1 hp).val.base z = x
  · exact (a.above hb hx hp z he ht).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have b := blowdown_over a.curve.1 hp
  have hw := a.curve.2.1
  have hf := a.boundary.1.1.2.1
  exact (contact_away (y := z) b hw hf he).trans
    (hb _ hz (fun h => ht (TransverseAt.away (y := z) b hw hf he h)))

include hb hx in
theorem decrease :
    (aboveContact (blowup a.curve.1 hp) (strict (blowdown a.curve.1 hp) {x} W)
      ((blowdown a.curve.1 hp).val.base ⁻¹' E)
      ((blowdown a.curve.1 hp).val.base ⁻¹' K) n).ncard < (aboveContact R W E K n).ncard := by
  have b := blowdown_over a.curve.1 hp
  apply ncard_drop b (a.finite_above n) hx
  intro z hz
  have hn : (blowdown a.curve.1 hp).val.base z ∉ ({x} : Set R.space) :=
    fun he => hz.2.2 (a.above hb hx hp z he hz.2.1)
  have hw := a.curve.2.1
  have hf := a.boundary.1.1.2.1
  exact ⟨⟨hz.1,fun h => hz.2.1 (TransverseAt.away (y := z) b hw hf hn h),
    fun h => hz.2.2 ((contact_away (y := z) b hw hf hn).trans h)⟩,hn⟩

end SurfacePair

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
