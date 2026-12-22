module

public import ANNS.ChapterIII.SurfaceParametersCenters

/-! # ANNS III.2.71–72. Embedded resolution of the strict curve over a compact set -/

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
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}

theorem resolve_curve {K : Set R.space} (hw : Codimension.Hypersurface R W) (hk : IsCompact K)
    (hd : ∀ z ∈ K ∩ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (Z : Set T.space) (m : ℕ), CurveSequence W π Z m ∧
      Steps π (Reduction.singularPart R W) m ∧ Over π (Reduction.singularPart R W) ∧ Codimension.Hypersurface T Z ∧
      ∀ z ∈ π.val.base ⁻¹' K ∩ Z, SmoothLocus.At T Z z 1 ∧ SimpleAt T Z z := by
  obtain ⟨T,π,Z,m,c,_,b,g,hz⟩ := linearize hw hk hd
  refine ⟨T,π,Z,m,c,c.singular_steps,c.over_singular,g,?_⟩
  intro z h
  have he := modeled_over (y := z) b hw.1 g.1 (hd _ ⟨h.1,c.subset h.2⟩)
  exact ⟨(hz z h.1).smooth g.1 he g.2.1 h.2,(hz z h.1).simple g.1 he g.2.1 h.2⟩

theorem resolve_compact (hw : Codimension.Hypersurface R W) (hk : IsCompact W)
    (hd : ∀ z ∈ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (Z : Set T.space) (m : ℕ), CurveSequence W π Z m ∧
      Steps π (Reduction.singularPart R W) m ∧ Over π (Reduction.singularPart R W) ∧ Simple T Z ∧ ∀ z ∈ Z, SmoothLocus.At T Z z 1 := by
  obtain ⟨T,π,Z,m,c,s,b,g,hz⟩ := resolve_curve hw hk (fun z h => hd z h.1)
  exact ⟨T,π,Z,m,c,s,b,simple_of_points g (fun z h => (hz z ⟨c.subset h,h⟩).2),
    fun z h => (hz z ⟨c.subset h,h⟩).1⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
