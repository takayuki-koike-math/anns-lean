module

public import ANNS.ChapterIII.SurfaceBoundaryNext

/-! # ANNS III.2.71–72. The complete boundary along a sequence resolving the strict curve -/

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

theorem CurveSequence.boundary (a : CurveSequence W π A n)
    (he : Simple R E) (hi : ∀ z ∈ K, IsolatedMeet R W E z) :
    ∃ F : Set T.space, π.val.base ⁻¹' (W ∪ E) = A ∪ F ∧ Simple T F ∧
      ∀ z ∈ π.val.base ⁻¹' K, IsolatedMeet T A F z := by
  induction a with
  | stop _ => exact ⟨E,rfl,he,hi⟩
  | @next R T W Z x n hw hp hx _ π _ ih =>
    have h := example_2_31_i hw.1
    have he' := analytic_union he.1.1.2.1 (one_analytic h x)
    have hi' := isolated_transform hw.1 hp hw hx he'
      (K := K) (fun z hz => isolated_insert h hw.2.1 he.1.1.2.1 x (hi z hz))
    obtain ⟨F,hF,hs,hz⟩ := ih (next_boundary hw.1 hp he) hi'
    refine ⟨F,?_,hs,hz⟩
    change π.val.base ⁻¹' ((blowdown hw.1 hp).val.base ⁻¹' (W ∪ E)) = Z ∪ F
    rw [union_transform _ hw.2.1 hx,hF]

theorem CurveSequence.exceptional (a : CurveSequence W π A n) (K : Set R.space) :
    ∃ F : Set T.space, π.val.base ⁻¹' W = A ∪ F ∧ Simple T F ∧
      ∀ z ∈ π.val.base ⁻¹' K, IsolatedMeet T A F z := by
  have he := Crossings.simple_empty a.target.1
  have hi (z) (_ : z ∈ K) : IsolatedMeet R W ∅ z :=
    (transverse_off a.target.2.1 he.1.1.2.1 (fun h => h.2)).isolated
  simpa only [union_empty] using a.boundary he hi

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
