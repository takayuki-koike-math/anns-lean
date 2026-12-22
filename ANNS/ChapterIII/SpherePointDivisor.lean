module

public import ANNS.ChapterIII.SphereParameterGerm
public import ANNS.ChapterIII.CurvePointClass

/-! # ANNS v1.2 p.517, III.2.178. The point equation and its square -/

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

open CategoryTheory AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterII.SheafModules
open Descent
open Descent.Frame (sec resM)
open AnalyticGeometry.CurveIndex AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)

open Principal
open scoped nonZeroDivisors
variable [T2Space X] [SecondCountableTopology X]



abbrev infinityPoint := CurveIndex.point A.manifold (A.pure_iff.mpr b) (infinity e)

abbrev infinityEquation (y : X) : LocalRing A.object y :=
  (Principal.equation A.manifold (infinityPoint b e)).germ y

theorem equation_regular (y : X) :
    infinityEquation b e y ∈ (LocalRing A.object y)⁰ :=
  Cartier.regular_of_ne A.manifold (equation_ne A.manifold (infinityPoint b e)) y

theorem equation_unit (hx : x ≠ infinity e) : IsUnit (infinityEquation b e x) := by
  by_contra h
  have he : x ∈ Along.zeros (Principal.equation A.manifold (infinityPoint b e)) := h
  rw [equation_zeros] at he
  exact hx he

theorem point_parameter : Associated (wGerm e) (infinityEquation b e (infinity e)) := by
  have hw : wGerm e ∈ IsLocalRing.maximalIdeal (LocalRing A.object (infinity e)) := by
    apply (A.object.value_eq_zero ⟨infinity e,infinity_mem e⟩ (w e)).mp
    exact (Atlas.value (A:=A) (w e) _).trans ((coord_zero_iff e (infinity_mem e)).mpr rfl)
  have hm : IsLocalRing.maximalIdeal (LocalRing A.object (infinity e)) =
      Ideal.span {infinityEquation b e (infinity e)} := by
    rw [infinityEquation,← equation_span]
    exact (Dimension.point_ideal (R:=A.object) (infinity e)).symm
  rw [hm] at hw
  exact coordinate_associated e _ (prime_at_point A.manifold (A.pure_iff.mpr b)
    (infinity e)).not_isUnit (Ideal.mem_span_singleton.mp hw)

theorem zero_germ :
    Associated (germAt A.object (infinity_mem e) (entry b e 1))
      (infinityEquation b e (infinity e) ^ 2) := by
  rw [minus_square,map_neg,map_pow]
  obtain ⟨u,hu⟩ := point_parameter b e
  refine ⟨-(u ^ 2),?_⟩
  rw [Units.val_neg,Units.val_pow_eq_pow_val,neg_mul,mul_neg,neg_neg,← mul_pow]
  exact congrArg (· ^ 2) hu

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
