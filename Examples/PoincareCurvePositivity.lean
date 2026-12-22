import ANNS.ChapterIII.PoincareCurvePositivity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6400
set_option maxHeartbeats 1650000

open Set Filter ANNS.ChapterIII ComplexGeometry ComplexTangent
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.Projective
open Atlas Tangent PoincareDescent CurveIntegration CanonicalCoordinates
open AnalyticGeometry AnalyticGeometry.CurveIndex AnalyticGeometry.Potentials.FlatLines
open Bidegree Bidegree.WithFrame FubiniStudy
open scoped LinearAlgebra.Projectivization
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Atlas X} (a : A.Pure 1)
    {c d : OpenPartialHomeomorph X (H 1)} (hc : A.Admits ⟨1,c⟩) (hd : A.Admits ⟨1,d⟩)
    {x : X} (hx : x ∈ c.source) (hy : x ∈ d.source)

section
include hc hd hx hy

example : jac c d x ≠ 0 := jac_ne hc hd hx hy

example : A.Good (jac c d) x := jac_good hc hd hx hy

example : (CanonicalCoordinates.display a hc).coefficient
    (CanonicalCoordinates.display a hd) 0 0 x = jac c d x :=
  display_change a hc hd hx hy

end

section
variable (b : B.Pure 1) (e : A.Equivalent B) (g : (canonical b).data.Metric)

example (hg : g.IsPositive) : (CanonicalCoordinates.metric a b e g).IsPositive :=
  CanonicalCoordinates.positive a b e g hg

example (i : X) : (CanonicalCoordinates.metric a b e g).lineTheta
    (CanonicalCoordinates.display a (CanonicalCoordinates.admitted b e i)) =
      g.lineTheta (PoincareDescent.dz b i) :=
  CanonicalCoordinates.theta a b e g i

end

variable [ConnectedSpace X] {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

example : (canonical a).data.Metric := canonicalMetric a hp u

example : (canonicalMetric a hp u).IsPositive := positive_original a hp u

example (i : X) {z : H 1} (hz : z ∈ ((PoincareDescent.pure hp u).coord i).target) :
    (canonicalMetric a hp u).lengthSq (diskFrame a hp u i)
        (((PoincareDescent.pure hp u).coord i).symm z) = (1 - ‖z 0‖^2)^2 / 2 :=
  length_original a hp u i hz

example (i : X) {z : H 1} (hz : z ∈ ((PoincareDescent.pure hp u).coord i).target) :
    evaluate (diskFrame a hp u i).domain z
        (Complex.I • (canonicalMetric a hp u).lineTheta (diskFrame a hp u i)) =
      omegaCoeff (-1) 2 z :=
  curvature_original a hp u i hz

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X]

include a hp u

example : 0 < algebraicDegree a (Line.cl (canonical a)) := canonical_degree_pos a hp u

example : 1 < genus A := disk_genus a hp u

example : algebraicDegree a (Line.cl (canonical a)) = 2 * (genus A : ℤ) - 2 :=
  (disk_reference a hp u).1

example : 0 < 2 * (genus A : ℤ) - 2 := (disk_reference a hp u).2.1

example : algebraicDegree a (Line.cl (canonical a)) = ((2 * genus A - 2 : ℕ) : ℤ) :=
  (disk_reference_nat a hp u).1

example [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric a) :
    Hodge.integral G ((canonical a).data.asBase ((canonicalMetric a hp u).chernReal ⊤)) =
      ((2 * (genus A : ℤ) - 2 : ℤ) : ℂ) :=
  disk_integral a hp u G

example : ∃ n : ℕ, ∃ F : X → ℙ ℂ (H (n+1)),
    A.ProperEmbedding (ProjectiveAtlas.standard n) F :=
  (disk_projective a hp u).1

variable (L : HolBundle.Object A 1)

example : (∃ h : L.data.Metric, h.IsPositive) ↔ 0 < algebraicDegree a (Line.cl L) :=
  (disk_projective a hp u).2 L

example {d : ℕ} (hd : 0 < d) (hL : algebraicDegree a (Line.cl L) = (d : ℤ)) :
    HasFlatStructure (flatFactor L (canonical a) (2 * genus A - 2) d) :=
  (disk_positive a hp u L hd hL).1

example {d : ℕ} (hd : 0 < d) (hL : algebraicDegree a (Line.cl L) = (d : ℤ)) :
    ∃ h : L.data.Metric, h.IsPositive ∧ ∀ x, centralCurvature h a x =
      ((d : ℝ) / (2 * (genus A : ℝ) - 2)) • centralCurvature (canonicalMetric a hp u) a x :=
  (disk_positive a hp u L hd hL).2

end

#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.jac
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.jac_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.jac_self
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.jac_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.jac_good
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.native_change
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.region
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.blade
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.blade_value
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.frame
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.display
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.base_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.target_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.coordinate_vector
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.vector_change
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.display_change
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.display_native
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.admitted
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.coordinateData
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.metric
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.length
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.phi
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.theta
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.curvature_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates.positive
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.canonicalMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.diskFrame
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.positive_original
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.length_original
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.curvature_original
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.canonical_degree_pos
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_genus
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_reference
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_reference_nat
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_projective
