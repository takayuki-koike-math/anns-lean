import ANNS.ChapterIII.EllipticTypeDegree

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6400
set_option maxHeartbeats 1750000

open Filter Set ANNS.ChapterIII ComplexGeometry ComplexTangent
open Atlas HolBundle Tangent KodairaEmbedding AnalyticGeometry.CurveIndex
open FiberExpansion.Elliptic EllipticDifferential
open scoped Topology

noncomputable section
attribute [local instance] AnalyticGeometry.CurveIndex.carrierCompact

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (p : Curve Λ) {z : ℂ}

example : ⇑(coord Λ p).symm = quotient Λ := inverse Λ p

example (x : Curve Λ) (hx : x ∈ (coord Λ p).source) :
    quotient Λ (coord Λ p x) = x := EllipticDifferential.right Λ p hx

example (z : H 1) (hx : quotient Λ z ∈ (coord Λ p).source) :
    quotient Λ (displacement Λ p z) = 0 := period Λ p hx

example (z : H 1) (hx : quotient Λ z ∈ (coord Λ p).source) :
    coord Λ p ∘ quotient Λ =ᶠ[𝓝 z] fun w ↦ w + displacement Λ p z :=
  lift_translation Λ p hx

example (x : Curve Λ) : ev (canonical (curveDim Λ)) x (form Λ) ≠ 0 :=
  nowhere Λ x

example (x : Curve Λ) (hx : x ∈ (coord Λ p).source) :
    evalFrame (canonical (curveDim Λ)) (EllipticDifferential.localFrame Λ p) x (form Λ) = 1 :=
  local_form Λ p hx

example (hz : project Λ z ∈ (coord Λ p).source) :
    HasDerivAt (fun w : ℂ ↦ coord Λ p (project Λ w) 0) 1 z :=
  parameter_deriv Λ p hz

example (hz : project Λ z ∈ (coord Λ p).source) :
    evalFrame (canonical (curveDim Λ)) (EllipticDifferential.localFrame Λ p)
      (project Λ z) (form Λ) * deriv (fun w : ℂ ↦ coord Λ p (project Λ w) 0) z = 1 :=
  pullback_dz Λ p hz

example : canonicalClass (curveDim Λ) = 0 := class_trivial Λ

section
variable [IsZLattice ℝ Λ]
attribute [local instance] FiberExpansion.Elliptic.connected FiberExpansion.Elliptic.compact

example : algebraicDegree (curveDim Λ) (canonicalClass (curveDim Λ)) = 0 :=
  (degree_genus Λ).1

example : genus (FiberExpansion.Elliptic.model Λ) = 1 := (degree_genus Λ).2

end

variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    (e : A.Biholo (FiberExpansion.Elliptic.model Λ))

example (x : X) : ev (canonical b) x (onCurveForm b Λ e) ≠ 0 :=
  onCurve_nonzero b Λ e x

example : IsCoveringMap (planeMap Λ e) := covers Λ e

example (i : X) (hz : planeMap Λ e z ∈ (torusChart Λ e i).source) :
    evalFrame (canonical b) (CanonicalCoordinates.frame b (admits Λ e i))
      (planeMap Λ e z) (onCurveForm b Λ e) *
      deriv (fun w : ℂ ↦ torusChart Λ e i (planeMap Λ e w) 0) z = 1 :=
  curve_pullback b Λ e i hz

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
include e in
example : algebraicDegree b (canonicalClass b) = 0 ∧ genus A = 1 :=
  onCurve_degree b Λ e

example : (∀ x, ev (canonical b) x (onCurveForm b Λ e) ≠ 0) ∧
    canonicalClass b = 0 ∧ algebraicDegree b (canonicalClass b) = 0 ∧ genus A = 1 :=
  elliptic_case b Λ e

end

#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.jac_translation
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.equal_dz
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.globalFrame
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.globalFrame_value
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.differential
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.value
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.coefficient
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.nonzero
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.quotient
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.coord
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.inverse
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.right
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.displacement
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.period
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.lift_translation
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.translations
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.form
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.localFrame
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.local_form
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.nowhere
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.project
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.project_mk
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.parameter_deriv
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.pullback_dz
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.class_of_frame
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.degree_of_frame
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.dzFrame
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.class_trivial
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.degree_genus
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.through
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.through_admits
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.through_source
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.through_change
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.through_jac
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.torusChart
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.admits
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.mem
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.torus_translations
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.onCurve
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.onCurveForm
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.onCurve_nonzero
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.planeMap
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.covers
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.local_coefficient
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.coordinate_deriv
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.curve_pullback
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.onCurve_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.EllipticDifferential.elliptic_case
