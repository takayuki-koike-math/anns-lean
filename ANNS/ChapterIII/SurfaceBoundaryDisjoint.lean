module

public import ANNS.ChapterIII.SurfaceBoundaryFiber

/-! # ANNS III.2.71–72. Adding a disjoint simple boundary -/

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

theorem union_near (he : AnalyticSubset R E) (hx : x ∉ E) :
    W =ᶠ[𝓝 x] W ∪ E := by
  filter_upwards [(analytic_closed he).isOpen_compl.eventually_mem hx] with z hz
  exact (or_iff_left (show z ∉ E from hz)).symm

theorem simple_join (hw : AnalyticSubset R W) (he : AnalyticSubset R E) (hx : x ∉ E)
    (ha : SimpleAt R W x) : SimpleAt R (W ∪ E) x := by
  refine ⟨normal_congr ha.1 (union_near he hx),?_⟩
  intro C hc hz
  have hle := (hc.1.2.1.2 W E hw he hc.1.2.2).resolve_right (fun h => hx (h hz))
  apply ha.2 C _ hz
  refine ⟨⟨hc.1.1,hc.1.2.1,hle⟩,?_⟩
  intro D hd hl
  exact hc.2 ⟨hd.1,hd.2.1,hd.2.2.trans subset_union_left⟩ hl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
