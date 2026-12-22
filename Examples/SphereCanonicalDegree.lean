import ANNS.ChapterIII.SphereCanonicalDegree

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6400
set_option maxHeartbeats 1750000

open Filter Set ANNS.ChapterIII ComplexGeometry ComplexTangent
open Atlas HolBundle Tangent KodairaEmbedding AnalyticGeometry.CurveIndex
open ANNS.Projective ProjectiveAtlas ProjectiveMetric AnalyticGeometry
open SphereDifferential
open scoped Topology

noncomputable section
attribute [local instance] CurveReference.sphere_countable CurveReference.sphere_connected
attribute [local instance] CurveIndex.carrierCompact

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}
    (b : A.Pure 1) (e : A.Biholo (standard 1)) {x : X}

example (h0 : x ∈ (coordinate e 0).source) (h1 : x ∈ (coordinate e 1).source) :
    D b e 0 x = (-(scalarCoord e 1 x)^2) • D b e 1 x := at_overlap b e h0 h1

example (h0 : x ∈ (coordinate e 0).source) :
    evalFrame (Tangent.bundle b) (frameAt b e 0) x (field b e) = 1 :=
  affine_value b e h0

example (t : ℂ) :
    evalFrame (Tangent.bundle b) (frameAt b e 1) (parameter e 1 t) (field b e) = -t^2 :=
  coefficient_at_infinity b e t

example : {y | ev (Tangent.bundle b) y (field b e) = 0} = {infinity e} := zeros b e
example : analyticOrderAt (infinityCoefficient b e) 0 = 2 := order_two b e
example (z : ℂ) :
    analyticOrderAt (fun t : ℂ ↦
      evalFrame (Tangent.bundle b) (frameAt b e 0) (parameter e 0 t) (field b e)) z = 0 :=
  affine_order b e z

example : entry b e 0 = 1 := trivial_first b e
example : entry b e 1 = -(w e)^2 := minus_square b e

example : canonicalClass b = -Line.cl (Tangent.bundle b) := canonical_tangent b

variable [T2Space X] [SecondCountableTopology X]

example : Associated (wGerm e) (infinityEquation b e (infinity e)) := point_parameter b e
example (y : X) : Associated ((equations b e).germ y) (infinityEquation b e y ^ 2) :=
  germ_square b e y

variable [ConnectedSpace X] [CompactSpace X]

example : fieldDivisor b e = (pointDivisor A.manifold (A.pure_iff.mpr b) (infinity e)) ^ 2 :=
  field_divisor b e
example : Cartier.toWeil A.manifold (fieldDivisor b e) =
    (2 : ℕ) • Principal.single (infinityPoint b e) := zero_divisor b e
example : algebraicDegree b (Line.cl (Tangent.bundle b)) = 2 := tangent_degree b e
example : algebraicDegree b (canonicalClass b) = -2 := SphereDifferential.degree b e
example : genus A = 0 := sphere_genus b e

example : Cartier.toWeil PointOnLine.manifold (fieldDivisor (pureStd 1) identitySphere) =
    (2:ℕ) • Principal.single PointOnLine.pointPrime := model_divisor

example : HolBundle.Isomorphic (Tangent.bundle (pureStd 1)) (AnalyticGeometry.Picard.Curve.twisting 2) :=
  model_twists.1

example : HolBundle.Isomorphic (Tangent.canonical (pureStd 1)) (AnalyticGeometry.Picard.Curve.twisting (-2)) :=
  model_twists.2

end

#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.carrierConnected
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.partialAt
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.partial_base
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.partial_change
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.basis
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.basis_value
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.vectorFrame
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.partialDisplay
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.partialVector
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.partial_value
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.transform
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.partial_nonzero
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.coefficient
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.coordinate
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.admitted
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.scalarCoord
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.good_scalar
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.infinity
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.finite_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.infinity_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.coord_zero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.jac_patches
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.D
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.at_overlap
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.vector
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.vector_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.vector_infinite
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.vector_read
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.good_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.good_infinite
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.vector_hol
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.field
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.field_value
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.frameAt
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.affine_value
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.second_value
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.zero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.parameter
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.parameter_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.scalar_parameter
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.coefficient_at_infinity
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.field_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.infinityCoefficient
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.order_two
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.affine_order
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.zeros
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.charts
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.cover
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.frameChart
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.frames
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.sheafSection
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.sheafSection_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.entry
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.entry_value
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.trivial_first
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.w
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.minus_square
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.parameter_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.chartMap
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.wGerm
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.wChart
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.into_wChart
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.pull_w
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.pull_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.coordinate_associated
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.infinityPoint
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.infinityEquation
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.equation_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.equation_unit
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.point_parameter
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.zero_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.equations
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.germ_square
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.fieldDivisor
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.field_divisor
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.zero_divisor
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.tangent_class
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.frame_agreement
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.canonical_cotangent
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.canonical_tangent
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.tangent_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.degree
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.sphere_genus
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.sphere_case
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.identitySphere
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.infinityPoint_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.model_divisor
#print axioms ANNS.ChapterIII.ComplexGeometry.SphereDifferential.model_twists
