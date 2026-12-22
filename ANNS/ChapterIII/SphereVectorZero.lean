module

public import ANNS.ChapterIII.SphereVectorField

/-! # ANNS v1.2 p.517, III.2.178. The sole zero of the extended vector field and its coefficient -/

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

abbrev frameAt (i : Fin 2) := vectorFrame b (admitted e i)

theorem affine_value (hx : x ∈ (coordinate e 0).source) :
    evalFrame (Tangent.bundle b) (frameAt b e 0) x (field b e) = 1 := by
  change (frameAt b e 0).read x (vector b e x) 0 = _
  rw [vector_finite b e hx,vector_read b e hx,Pi.single_eq_same]

theorem second_value (hx : x ∈ (coordinate e 1).source) :
    evalFrame (Tangent.bundle b) (frameAt b e 1) x (field b e) = -(scalarCoord e 1 x)^2 := by
  change (frameAt b e 1).read x (vector b e x) 0 = _
  rw [vector_infinite b e hx,map_smul,vector_read b e hx,Pi.smul_apply,Pi.single_eq_same,
    smul_eq_mul,mul_one]

theorem zero_iff : ev (Tangent.bundle b) x (field b e) = 0 ↔ x = infinity e := by
  constructor
  · intro hz
    by_contra h
    exact partial_nonzero b (admitted e 0) ((finite_iff e).mpr h)
      ((vector_finite b e ((finite_iff e).mpr h)).symm.trans hz)
  · intro he
    subst x
    rw [field_value,vector_infinite b e (infinity_mem e),
      (coord_zero_iff e (infinity_mem e)).mpr rfl]
    simp

abbrev parameter (i : Fin 2) (t : ℂ) : X := e.e.symm (affinePoint i t)

theorem parameter_mem (i : Fin 2) (t : ℂ) : parameter e i t ∈ (coordinate e i).source := by
  rw [through_source,parameter,e.e.apply_symm_apply]
  exact Annuli.affine_mem i t

theorem scalar_parameter (i : Fin 2) (t : ℂ) : scalarCoord e i (parameter e i t) = t := by
  change patch i (e.e (e.e.symm (affinePoint i t))) 0 = _
  rw [e.e.apply_symm_apply,affine_chart]
  rfl

theorem coefficient_at_infinity (t : ℂ) :
    evalFrame (Tangent.bundle b) (frameAt b e 1) (parameter e 1 t) (field b e) = -t^2 := by
  rw [second_value b e (parameter_mem e 1 t),scalar_parameter]

theorem field_ne : field b e ≠ 0 := by
  intro he
  have hh := affine_value b e (parameter_mem e 0 0)
  rw [he,map_zero] at hh
  exact zero_ne_one hh

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
