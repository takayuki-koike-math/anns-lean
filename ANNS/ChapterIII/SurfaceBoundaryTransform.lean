module

public import ANNS.ChapterIII.SurfaceBoundaryPair

/-! # ANNS III.2.71–72. The surface pair after a point blowup at a nontransverse intersection -/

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

namespace SurfacePair

variable (a : SurfacePair R W E K)
    (hp : a.curve.1.chart.dimension x = 1+1) (hx : x ∈ W ∩ E)

include a in
theorem at_meet (ht : ¬ TransverseAt R W E x) : x ∈ W ∩ E :=
  Classical.byContradiction fun h => ht (transverse_off a.curve.2.1 a.boundary.1.1.2.1 h)

include hx in
theorem union :
    (blowdown a.curve.1 hp).val.base ⁻¹' (W ∪ E) =
      strict (blowdown a.curve.1 hp) {x} W ∪ ((blowdown a.curve.1 hp).val.base ⁻¹' E) := by
  rw [union_transform _ a.curve.2.1 hx.1,
    union_eq_self_of_subset_right (singleton_subset_iff.mpr hx.2)]

include hx in
theorem transform :
    SurfacePair (blowup a.curve.1 hp)
      (strict (blowdown a.curve.1 hp) {x} W)
      ((blowdown a.curve.1 hp).val.base ⁻¹' E)
      ((blowdown a.curve.1 hp).val.base ⁻¹' K) := by
  have b := blowdown_over a.curve.1 hp
  have g := (PointBlowup.manifold a.curve.1 hp).1
  refine ⟨strict_hypersurface a.curve.1 hp a.curve hx.1,
    blowdown_simple a.curve.1 hp a.boundary,b.proper.isCompact_preimage a.compact,
    fun z hz => modeled_over (y := z) b a.curve.1 g (a.surface _ hz),?_,
    isolated_transform a.curve.1 hp a.curve hx.1 a.boundary.1.1.2.1 a.isolated⟩
  intro z hz
  by_cases he : (blowdown a.curve.1 hp).val.base z = x
  · exact LinearAt.above a.curve.1 hp a.curve.2.1 hx.1 z he
      (a.linear x (he ▸ hz))
  exact LinearAt.away b a.curve.2.1 he (a.linear _ hz)

end SurfacePair

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
