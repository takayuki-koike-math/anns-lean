module

public import ANNS.ChapterIII.SphereTangentClass
public import ANNS.ChapterIII.CurveReferenceProjectiveLine

/-! # ANNS v1.2 p.517, III.2.178. From the tangent divisor to canonical degree and genus -/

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

attribute [local instance] CurveIndex.carrierCompact
variable [CompactSpace X] [ConnectedSpace X]

include e in
theorem tangent_degree : algebraicDegree b (Line.cl (Tangent.bundle b)) = 2 := by
  rw [tangent_class b e,map_nsmul,value_one]
  norm_num

include e in
theorem degree : algebraicDegree b (canonicalClass b) = -2 := by
  rw [canonical_tangent,map_neg,tangent_degree b e]

include b e in
theorem sphere_genus : genus A = 0 := by
  have hh := (CurveIndex.canonical_degree b).symm.trans (degree b e)
  omega

/-- Genus is a conclusion. The divisor is computed from the two coefficients of the field. -/
theorem sphere_case :
    {y | ev (Tangent.bundle b) y (field b e) = 0} = {infinity e} ∧
      analyticOrderAt (infinityCoefficient b e) 0 = 2 ∧
      Cartier.toWeil A.manifold (fieldDivisor b e) =
        (2:ℕ) • Principal.single (infinityPoint b e) ∧
      algebraicDegree b (Line.cl (Tangent.bundle b)) = 2 ∧
      algebraicDegree b (canonicalClass b) = -2 ∧ genus A = 0 :=
  ⟨zeros b e,order_two b e,zero_divisor b e,tangent_degree b e,degree b e,sphere_genus b e⟩

open AnalyticGeometry.Picard.Curve

def identitySphere : (standard 1).Biholo (standard 1) :=
  ⟨Equiv.refl _,Atlas.identity _,Atlas.identity _⟩

attribute [local instance] CurveReference.sphere_countable CurveReference.sphere_connected

theorem infinityPoint_eq :
    infinityPoint (pureStd 1) identitySphere = PointOnLine.pointPrime :=
  Subtype.ext rfl

theorem model_divisor :
    Cartier.toWeil PointOnLine.manifold (fieldDivisor (pureStd 1) identitySphere) =
      (2:ℕ) • Principal.single PointOnLine.pointPrime :=
  (zero_divisor (pureStd 1) identitySphere).trans
    (congrArg (fun p ↦ (2:ℕ) • Principal.single p) infinityPoint_eq)

theorem model_twists :
    HolBundle.Isomorphic (Tangent.bundle (pureStd 1)) (twisting 2) ∧
    HolBundle.Isomorphic (Tangent.canonical (pureStd 1)) (twisting (-2)) :=
  ⟨(CurveReference.sphere_twist _ 2).mp (tangent_degree (pureStd 1) identitySphere),
   (CurveReference.sphere_twist _ (-2)).mp (degree (pureStd 1) identitySphere)⟩

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
