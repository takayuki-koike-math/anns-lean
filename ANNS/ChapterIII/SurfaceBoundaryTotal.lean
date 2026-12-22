module

public import ANNS.ChapterIII.SurfaceBoundaryInduction

/-! # ANNS III.2.71–72. Embedded resolution of the full support of an arbitrary curve on a surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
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

/-- No assumptions on the tangent cone, the number of branches or
singularities. The conclusion concerns the full inverse image, including
every exceptional line. -/
theorem resolve_total (hw : Hypersurface R W) (hk : IsCompact K)
    (hd : ∀ z ∈ K ∩ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ),
      Steps π W m ∧ Over π W ∧ Hypersurface T (π.val.base ⁻¹' W) ∧
      ∀ z ∈ π.val.base ⁻¹' (K ∩ W), SimpleAt T (π.val.base ⁻¹' W) z := by
  obtain ⟨T,π,Z,F,m,_,s,_,e,a⟩ := reduce_pair hw (hk.inter_right (analytic_closed hw.2.1)) hd
  obtain ⟨S,ρ,n,t,g,hz⟩ := a.resolve
  rw [← e] at t hz
  have hs := s.comp t
  have hf := finite_vanishing (example_2_31_i hw.1) hw.2.1
  have hn := (nonzero_of_invertible (invertible_hypersurface hw)).dense hw.1 hf
  rw [support_vanishing hw.2.1] at hn
  have b := hs.over hw.2.1 hn
  exact ⟨S,ρ ≫ π,m+n,hs,b,hypersurface_pull b g hw,fun z h => hz z h h.2⟩

theorem resolve_total_compact (hw : Hypersurface R W) (hk : IsCompact W)
    (hd : ∀ z ∈ W, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ),
      Steps π W m ∧ Over π W ∧ Simple T (π.val.base ⁻¹' W) := by
  obtain ⟨T,π,m,s,b,g,hz⟩ := resolve_total hw hk (fun z h => hd z h.1)
  exact ⟨T,π,m,s,b,simple_of_points g (fun z h => hz z ⟨h,h⟩)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
