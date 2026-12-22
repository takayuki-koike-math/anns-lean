module

public import ANNS.ChapterIII.SurfaceBoundarySequence

/-! # ANNS III.2.71–72. A smooth strict curve and a simple boundary with isolated incidence -/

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

/-- The strict curve is smooth over K. Its intersections with the boundary
are isolated there, with tangency and triple points still allowed. -/
structure SurfacePair (R : LocRingSpC) (W E K : Set R.space) : Prop where
  curve : Hypersurface R W
  boundary : Simple R E
  compact : IsCompact K
  surface : ∀ z ∈ K, ModeledAt R z 2
  linear : ∀ z ∈ K, LinearAt R W z
  isolated : ∀ z ∈ K, IsolatedMeet R W E z

theorem reduce_pair (hw : Hypersurface R W) (hk : IsCompact K)
    (hd : ∀ z ∈ K, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (Z F : Set T.space) (m : ℕ),
      CurveSequence W π Z m ∧ Steps π W m ∧ Over π W ∧ π.val.base ⁻¹' W = Z ∪ F ∧
      SurfacePair T Z F (π.val.base ⁻¹' K) := by
  obtain ⟨T,π,Z,m,c,s,b,g,hz⟩ := linearize hw hk (fun z hz => hd z hz.1)
  obtain ⟨F,hF,hs,hi⟩ := c.exceptional K
  exact ⟨T,π,Z,F,m,c,s,b,hF,g,hs,b.proper.isCompact_preimage hk,
    fun z he => modeled_over (y := z) b hw.1 g.1 (hd _ he),hz,hi⟩

namespace SurfacePair

variable (a : SurfacePair R W E K)

include a in
theorem finite : (K ∩ (W ∩ E)).Finite :=
  isolated_finite (example_2_31_i a.curve.1) a.curve.2.1 a.boundary.1.1.2.1 a.compact a.isolated

include a in
theorem simple (hx : x ∈ K) (hx' : x ∈ W ∪ E) (ht : TransverseAt R W E x) :
    SimpleAt R (W ∪ E) x := by
  by_cases hw : x ∈ W
  · by_cases he : x ∈ E
    · exact transverse a.curve.1 (a.surface x hx) a.curve a.boundary.1.1 ⟨hw,he⟩ ht
    apply simple_join a.curve.2.1 a.boundary.1.1.2.1 he
    exact (a.linear _ hx).simple a.curve.1 (a.surface _ hx) a.curve.2.1 hw
  rw [union_comm]
  exact simple_join a.boundary.1.1.2.1 a.curve.2.1 hw (of_simple a.boundary (hx'.resolve_left hw))

end SurfacePair

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
