module

public import ANNS.ChapterIII.SurfaceContactImage

/-! # ANNS III.2.71–72. Decrease for the strict curve against the reduced total boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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
variable (h : IsComplexManifold R) (hp : h.chart.dimension x = 1+1)
    (hw : AnalyticSubset R W) (hx : x ∈ W)
    (z : (blowup h hp).space) (hz : (blowdown h hp).val.base z = x)

include hw hx hz in
theorem LinearAt.above (hl : LinearAt R W x) :
    LinearAt (blowup h hp) (strict (blowdown h hp) {x} W) z := by
  rw [← hz] at hl
  obtain ⟨a,q,hn⟩ := hl
  obtain ⟨s,w,m,t,r,_⟩ := Equation.above h hp hw hx z hz q
  exact ⟨w,r,linear_up (frame (PointBlowup.manifold h hp).1 (surface_above h hp z hz))
    t.exceptional.not_isUnit (t.smooth hn).2⟩

include hw hx hz in
theorem contact_above (he : Hypersurface R E) (hx' : x ∈ E)
    (hl : LinearAt R W x) (hi : IsolatedMeet R W E x)
    (ht : ¬ TransverseAt (blowup h hp) (strict (blowdown h hp) {x} W)
      ((blowdown h hp).val.base ⁻¹' E) z) :
    contactAt (blowup h hp) (strict (blowdown h hp) {x} W)
      ((blowdown h hp).val.base ⁻¹' E) z + 1 ≤ contactAt R W E x := by
  have g := (PointBlowup.manifold h hp).1
  have := ((corollary_2_5 g).2 z).2.1
  rw [← hz] at hl hi hx'
  conv_rhs => rw [← hz]
  obtain ⟨a,q,hn⟩ := hl
  obtain ⟨s,w,m,t,r,_⟩ := Equation.above h hp hw hx z hz q
  obtain ⟨b,p⟩ := of_hypersurface he ((blowdown h hp).val.base z)
  have hb := (p.zero_iff he.2.1).mp hx'
  obtain ⟨v,hv⟩ := divides_first t.fiber hb
  have hr := preimage_eq (example_2_31_i h) (example_2_31_i g) he.2.1 p.ideal hv
  rw [IsolatedMeet,meet_pair q p] at hi
  have hm : meetIdeal (blowup h hp) (strict (blowdown h hp) {x} W)
      ((blowdown h hp).val.base ⁻¹' E) z = boundaryPair s w v := by
    rw [meetIdeal,r.ideal,hr,boundaryPair]
  rw [TransverseAt,hm] at ht
  rw [contactAt,contactAt,hm,hr,meet_pair q p,p.ideal]
  exact contact_drop (blowdown_chart h hp z hz) (frame g (surface_above h hp z hz))
    t.fiber t.exceptional ((q.zero_iff hw).mp (by rwa [hz])) hn hb hi
    (t.smooth hn).1 hv (t.smooth hn).2 ht

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
