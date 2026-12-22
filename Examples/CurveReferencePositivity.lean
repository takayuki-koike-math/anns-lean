import ANNS.ChapterIII.CurveReferencePositivity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
open Filter Set ANNS.Projective ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.WeierstrassPlane ComplexGeometry.ProjectiveAtlas ComplexTangent
open scoped Topology PeriodPair LinearAlgebra.Projectivization
noncomputable section
open HolBundle KodairaEmbedding
open AnalyticGeometry AnalyticGeometry.CurveIndex
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] compactTorus connectedTorus hausdorffTorus
open CurveReference Picard.Curve ProjectiveMetric ProjectiveMetric.QuotientLine
open CurveIntegration AnalyticGeometry.Potentials.FlatLines
open HolBundle.Presentation HolBundle.Presentation.Hodge
attribute [local instance] sphere_countable sphere_connected

example : Line.cl (dualLine 1) =
    lineOf PointOnLine.manifold (Principal.single PointOnLine.pointPrime) :=
  hyperplane_point

example : algebraicDegree (pureStd 1) (Line.cl (dualLine 1)) = 1 :=
  hyperplane_degree

example (u : PicOne) : algebraicDegree (pureStd 1) u = projectiveDegree u :=
  sphere_degree u

example (u : LineDegree.BundleOnLine) (m : ℤ) :
    algebraicDegree (pureStd 1) (Line.cl u) = m ↔ Isomorphic u (twisting m) :=
  sphere_twist u m

example : (QuotientLine.metric 1).IsPositive := sphere_case.2

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y] [ConnectedSpace Y]
    (a : A.Pure 1) (b : B.Pure 1) (e : A.Biholo B) (M : HolBundle.Object B 1)

example : A.Immersion B e.e := immersion e

example : algebraicDegree a (Line.cl (M.data.pullObject e.hol)) =
    algebraicDegree b (Line.cl M) := degree_pull a b e M

example (g : M.data.Metric) (hg : g.IsPositive) :
    (pullMetric e M g).IsPositive := pullMetric_positive e M g hg

variable (s : A.Biholo (standard 1)) (Λ : PeriodPair) (u : A.Biholo (torusAtlas Λ))

example : A.ProperEmbedding (standard 1) s.e := sphere_embedding s

example : algebraicDegree a (Line.cl (sphereLine s)) = 1 := (sphere_reference a s).1

example : (sphereMetric s).IsPositive := (sphere_reference a s).2

example : A.ProperEmbedding (standard 2) (parametrization Λ ∘ u.e) :=
  (elliptic_embedding Λ u).1

example : range (parametrization Λ ∘ u.e) = cubic Λ := (elliptic_embedding Λ u).2

example : algebraicDegree a (Line.cl (ellipticLine Λ u)) = 3 :=
  (elliptic_reference a Λ u).1

example : (ellipticMetric Λ u).IsPositive := (elliptic_reference a Λ u).2

variable (L : HolBundle.Object A 1) {d : ℕ} (hd : 0 < d)
    (hL : algebraicDegree a (Line.cl L) = (d : ℤ))
include hd hL

example : HasFlatStructure (flatFactor L (sphereLine s) 1 d) :=
  (sphere_positive a L s hd hL).1

example : ∃ h : L.data.Metric, h.IsPositive ∧
    ∀ x, centralCurvature h a x = (d : ℝ) • centralCurvature (sphereMetric s) a x :=
  (sphere_positive a L s hd hL).2

example : HasFlatStructure (flatFactor L (ellipticLine Λ u) 3 d) :=
  (elliptic_positive a L Λ u hd hL).1

example : ∃ h : L.data.Metric, h.IsPositive ∧
    ∀ x, centralCurvature h a x = ((d : ℝ) / 3) • centralCurvature (ellipticMetric Λ u) a x :=
  (elliptic_positive a L Λ u hd hL).2

end

#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.immersion
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.branch
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.degree_restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.degree_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphere_countable
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphere_connected
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.hyperplane_point
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.hyperplane_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphere_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphere_twist
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphere_case
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.identity
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.pullMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.pullMetric_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.pullMetric_weight
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphereLine
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphereMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphere_reference
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.ellipticLine
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.ellipticMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.elliptic_reference
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.elliptic_embedding
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphere_embedding
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.prescribed_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.sphere_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveReference.elliptic_positive
