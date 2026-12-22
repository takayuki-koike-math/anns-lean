module

public import ANNS.ChapterIII.CurveTranslationFrame
public import ANNS.ChapterIII.FiberEllipticCurve

/-! # ANNS v1.2 p.517, III.2.178. Local inverse of the plane projection, including its translation constant -/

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
namespace ANNS.ChapterIII.ComplexGeometry.EllipticDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1)


open FiberExpansion.Elliptic

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]

abbrev quotient (z : H 1) : Curve Λ := (uniformize Λ).projection z

abbrev coord (p : Curve Λ) : OpenPartialHomeomorph (Curve Λ) (H 1) :=
  (curveDim Λ).coord p

theorem inverse (p : Curve Λ) : ⇑(coord Λ p).symm = quotient Λ :=
  (uniformize Λ).liftChart_symm _

theorem right (p : Curve Λ) {x : Curve Λ} (hx : x ∈ (coord Λ p).source) :
    quotient Λ (coord Λ p x) = x := by
  rw [← inverse Λ p]
  exact (coord Λ p).left_inv hx

def displacement (p : Curve Λ) (z : H 1) := coord Λ p (quotient Λ z) - z

theorem period (p : Curve Λ) {z : H 1} (hx : quotient Λ z ∈ (coord Λ p).source) :
    quotient Λ (displacement Λ p z) = 0 := by
  unfold displacement quotient
  rw [map_sub]
  exact sub_eq_zero.mpr (right Λ p hx)

theorem lift_translation (p : Curve Λ) {z : H 1} (hx : quotient Λ z ∈ (coord Λ p).source) :
    coord Λ p ∘ quotient Λ =ᶠ[𝓝 z] fun w ↦ w + displacement Λ p z := by
  have hz : z + displacement Λ p z ∈ (coord Λ p).target := by
    rw [displacement,add_sub_cancel]
    exact (coord Λ p).map_source hx
  have h : ContinuousAt (fun w ↦ w + displacement Λ p z) z :=
    continuousAt_id.add continuousAt_const
  filter_upwards [h.eventually ((coord Λ p).open_target.eventually_mem hz)] with w hw
  have ht : (coord Λ p).symm (w + displacement Λ p z) = quotient Λ w := by
    rw [inverse]
    refine (map_add (uniformize Λ).projection w _).trans ?_
    change quotient Λ w + quotient Λ (displacement Λ p z) = quotient Λ w
    rw [period Λ p hx,add_zero]
  exact (congrArg (coord Λ p) ht.symm).trans ((coord Λ p).right_inv hw)

theorem translations (i j x : Curve Λ) (hi : x ∈ (coord Λ i).source)
    (hj : x ∈ (coord Λ j).source) :
    ∃ z, coord Λ j ∘ (coord Λ i).symm =ᶠ[𝓝 (coord Λ i x)] fun w ↦ w + z :=
  FiberExpansion.Elliptic.translate (uniformize Λ) i j hi hj

end ANNS.ChapterIII.ComplexGeometry.EllipticDifferential
