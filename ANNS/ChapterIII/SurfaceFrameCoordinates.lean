module

public import ANNS.ChapterIII.SurfaceFrameTransfer

/-! # ANNS III.2.71–72. Dual coordinate derivatives in the stalk of an atlas -/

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

theorem chart_scalar (c : Center M p n) (a : ℂ) :
    chartEquiv c (LocalCoordinates.scalar M.object p a) = GermDer.scalar (H (n+1)) a :=
  Subtype.ext (read_scalar c a)

def line (c : Center M p n) (v : H (n+1)) : FieldDer (LocalCoordinates.scalar M.object p) :=
  (GermDer.direction v).pull (chartEquiv c) (chart_scalar c)

theorem line_coordinate (c : Center M p n) (v : H (n+1)) (i : Fin (n+1)) :
    line c v (coordinate c i) = LocalCoordinates.scalar M.object p (v i) := by
  apply (chartEquiv c).injective
  rw [line,FieldDer.pull_apply,chart_scalar]
  let L : H (n+1) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  apply GermDer.linear v L
  change ((chartProbe c).probe (coordinate c i)).val = _
  rw [coordinate_value]
  rfl

def coordinate_frame (c : Center M p 1) :
    Partials (LocalCoordinates.scalar M.object p) (coordinate c 0) (coordinate c 1) where
  dx := line c (Pi.single 0 1)
  dy := line c (Pi.single 1 1)
  xx := by rw [line_coordinate,Pi.single_eq_same,map_one]
  xy := by rw [line_coordinate,Pi.single_eq_of_ne (by decide),map_zero]
  yx := by rw [line_coordinate,Pi.single_eq_of_ne (by decide),map_zero]
  yy := by rw [line_coordinate,Pi.single_eq_same,map_one]

theorem chart_frame (c : Center M p 1) : HasFrame (LocalCoordinates.scalar M.object p) :=
  ⟨_,_,coordinate_pair c 0,⟨coordinate_frame c⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
