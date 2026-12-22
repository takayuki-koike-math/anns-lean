module

public import ANNS.ChapterIII.SurfaceParametersPull

/-! # ANNS III.2.71–72. The linear criterion for a smooth curve and a single coordinate axis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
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

theorem atlas_space (h : IsComplexManifold R) : IsComplexSpace h.chart.atlas.object := by
  let := h.hausdorff
  let := h.countable
  exact example_2_31_i h.chart.atlas.manifold

theorem LinearAt.center (h : IsComplexManifold R) (hd : ModeledAt R x 2)
    (hw : AnalyticSubset R W) (hx : x ∈ W) (hl : LinearAt R W x) :
    ∃ c : Center h.chart.atlas x 1, ∀ᶠ z in 𝓝 x, z ∈ W ↔ c.e z 0 = 0 := by
  let i := h.chart.identification.hom
  have : LocallyRingedSpace.IsOpenImmersion i.val := iso_open h.chart.identification
  have k := atlas_space h
  have hp : h.chart.dimension x = 1+1 := h.chart.dimension_iff.mpr hd
  have hw' : AnalyticSubset h.chart.atlas.object W := analytic_preimage hw i
  have hl' : LinearAt h.chart.atlas.object W x :=
    LinearAt.pull (π := i) (y := x) (example_2_31_i h) k hw (openStalk i x).bijective hl
  exact chart_linear k (origin h hp) hw' hx hl'

theorem LinearAt.smooth (h : IsComplexManifold R) (hd : ModeledAt R x 2)
    (hw : AnalyticSubset R W) (hx : x ∈ W) (hl : LinearAt R W x) :
    SmoothLocus.At R W x 1 := by
  obtain ⟨c,he⟩ := hl.center h hd hw hx
  have := iso_open h.chart.identification
  have hb : SmoothLocus.At h.chart.atlas.object W x 1 := axis_in_chart c 0 he
  exact SmoothLocus.open_image (R := h.chart.atlas.object) (T := R) (x := x)
    (n := 1) h.chart.identification.hom W hb

theorem LinearAt.simple (h : IsComplexManifold R) (hd : ModeledAt R x 2)
    (hw : AnalyticSubset R W) (hx : x ∈ W) (hl : LinearAt R W x) :
    SimpleAt R W x := by
  obtain ⟨c,he⟩ := hl.center h hd hw hx
  have := iso_open h.chart.identification.symm
  have hw' : AnalyticSubset h.chart.atlas.object W :=
    analytic_preimage hw h.chart.identification.hom
  exact SimpleAt.open_pull (y := x) h.chart.identification.symm.hom (atlas_space h)
    (example_2_31_i h) hw' (of_one_axis (atlas_space h) hw' c 0 he)

theorem linear_iff (hw : Codimension.Hypersurface R W) (hd : ModeledAt R x 2)
    (hx : x ∈ W) : LinearAt R W x ↔ SmoothLocus.At R W x 1 :=
  ⟨fun hl => hl.smooth hw.1 hd hw.2.1 hx,
    fun hs => linear_of_regular hw (SmoothLocus.regularPart_iff.mpr ⟨1,hs⟩)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
