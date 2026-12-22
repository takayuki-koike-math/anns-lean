module

public import ANNS.ChapterIII.SphereCoordinateChange

/-! # ANNS v1.2 p.517, III.2.178. Extending the affine vector field across infinity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.SphereDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1) {x : X} {c d : OpenPartialHomeomorph X (H 1)}


open ANNS.Projective ProjectiveAtlas ProjectiveMetric
open AnalyticGeometry
open EllipticDifferential (through through_admits through_source through_jac)

variable (e : A.Biholo (standard 1))

/-- Extend the affine vector field by using the coefficient −w² in the
second coordinate. No neighborhood of infinity is deleted. -/
def vector (y : X) : (Tangent.bundle b).V y :=
  if y ∈ (coordinate e 0).source then D b e 0 y
  else (-(scalarCoord e 1 y)^2) • D b e 1 y

theorem vector_finite (h0 : x ∈ (coordinate e 0).source) :
    vector b e x = D b e 0 x := ite_eq_left h0

theorem vector_infinite (h1 : x ∈ (coordinate e 1).source) :
    vector b e x = (-(scalarCoord e 1 x)^2) • D b e 1 x := by
  by_cases h0 : x ∈ (coordinate e 0).source
  · exact (vector_finite b e h0).trans (at_overlap b e h0 h1)
  · exact ite_eq_right h0

theorem vector_read {i : Fin 2} (hi : x ∈ (coordinate e i).source) :
    (vectorFrame b (admitted e i)).read x (D b e i x) = Pi.single 0 1 :=
  (vectorFrame b (admitted e i)).read_write hi _

theorem good_finite (hx : x ∈ (coordinate e 0).source) :
    (Tangent.bundle b).data.Good (vector b e) x := by
  apply ((vectorFrame b (admitted e 0)).good_iff hx).mpr
  apply (good_const (Pi.single (0:Fin 1) (1:ℂ))).congr
  filter_upwards [(coordinate e 0).open_source.eventually_mem hx] with y hy
  rw [vector_finite b e hy,vector_read b e hy]

theorem good_infinite (hx : x ∈ (coordinate e 1).source) :
    (Tangent.bundle b).data.Good (vector b e) x := by
  apply ((vectorFrame b (admitted e 1)).good_iff hx).mpr
  have hg := good_scalar e 1 hx
  have hs : AnalyticAt ℂ (fun t : ℂ ↦ -t^2) (scalarCoord e 1 x) :=
    (analyticAt_id.pow 2).neg
  apply ((hg.postcomp hs).smul (good_const (Pi.single (0:Fin 1) (1:ℂ)))).congr
  filter_upwards [(coordinate e 1).open_source.eventually_mem hx] with y hy
  rw [vector_infinite b e hy,map_smul,vector_read b e hy]
  rfl

theorem vector_hol (x : X) : (Tangent.bundle b).data.Good (vector b e) x := by
  by_cases h : x = infinity e
  · subst x
    exact good_infinite b e (infinity_mem e)
  exact good_finite b e ((finite_iff e).mpr h)

/-- The section of the actual holomorphic tangent bundle. -/
def field : Global (Tangent.bundle b) :=
  ⟨fun y ↦ vector b e y.val,((Tangent.bundle b).data.section_criterion _
    (vector b e) (fun _ ↦ rfl)).mpr (fun y _ ↦ vector_hol b e y)⟩

theorem field_value (x : X) : ev (Tangent.bundle b) x (field b e) = vector b e x := rfl

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
