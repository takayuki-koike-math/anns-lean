module

public import ANNS.ChapterIII.SurfaceFrameCoordinates

/-! # ANNS III.2.71–72. Coordinate-free Tjurina ideals on smooth surface stalks -/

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

abbrev constants (R : LocRingSpC) (x : R.space) := LocalCoordinates.scalar R x

theorem complex_residue (R : LocRingSpC) (x : R.space) : Coeff (constants R x) :=
  fun a => ⟨R.germValue x a,remove_constant R x a⟩

theorem compatible (π : T ⟶ R) (y : T.space) (a : ℂ) :
    sharp π y (constants R _ a) = constants T y a := by
  change localMap π y _ = _
  rw [constants,local_scalar]

theorem frame (h : IsComplexManifold R) (hx : ModeledAt R x 2) :
    HasFrame (constants R x) := by
  let i := h.chart.identification.hom
  have : LocallyRingedSpace.IsOpenImmersion i.val := iso_open h.chart.identification
  have hp : h.chart.dimension x = 1+1 := h.chart.dimension_iff.mpr hx
  exact (chart_frame (origin h hp)).pull (openStalk i x) (compatible i x)

abbrev tj (R : LocRingSpC) (x : R.space) (a : LocalRing R x) :=
  jac (constants R x) a

theorem tj_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (y : T.space) (a : LocalRing R (i.val.base y)) :
    Ideal.map (sharp i y) (tj R _ a) = tj T y (sharp i y a) :=
  jac_map (openStalk i y) (compatible i y) a

theorem surface_dimension (h : IsComplexManifold R) (hd : ModeledAt R x 2) :
    ringKrullDim (LocalRing R x) ≤ 2 := by
  have he := (Dimension.smooth_iff h.chart x).mpr hd
  rw [Dimension.formula_158] at he
  exact he.le

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
