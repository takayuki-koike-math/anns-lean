module

public import ANNS.ChapterIII.EllipticUniformizer

/-! # ANNS v1.2 p.517, III.2.178. The global differential has pullback dz on the complex plane -/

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

abbrev form : Global (canonical (curveDim Λ)) :=
  differential (curveDim Λ) (coord Λ) (curveDim Λ).admitted (curveDim Λ).mem (translations Λ)

abbrev localFrame (p : Curve Λ) : (canonical (curveDim Λ)).data.Frame (region (coord Λ p)) :=
  CanonicalCoordinates.frame (curveDim Λ) ((curveDim Λ).admitted p)

theorem local_form (p : Curve Λ) {x : Curve Λ} (hx : x ∈ (coord Λ p).source) :
    evalFrame (canonical (curveDim Λ)) (localFrame Λ p) x (form Λ) = 1 :=
  coefficient _ _ _ _ _ p hx

theorem nowhere (x : Curve Λ) :
    ev (canonical (curveDim Λ)) x (form Λ) ≠ 0 :=
  nonzero (curveDim Λ) _ _ _ _ x

/-- The actual complex quotient projection, in scalar coordinates. -/
def project (z : ℂ) : Curve Λ := quotient Λ (toPlane.symm z)

theorem project_mk (z : ℂ) :
    project Λ z = QuotientAddGroup.mk (s:=Λ.toAddSubgroup) z := by
  change QuotientAddGroup.mk (s:=Λ.toAddSubgroup) (toPlane (toPlane.symm z)) = _
  rw [toPlane.apply_symm_apply]

theorem parameter_deriv (p : Curve Λ) {z : ℂ} (hx : project Λ z ∈ (coord Λ p).source) :
    HasDerivAt (fun w : ℂ ↦ coord Λ p (project Λ w) 0) 1 z := by
  let t := displacement Λ p (toPlane.symm z) 0
  have ht : HasDerivAt (fun w : ℂ ↦ w + t) 1 z := (hasDerivAt_id z).add_const t
  apply ht.congr_of_eventuallyEq
  filter_upwards [(toPlane.symm.continuous.continuousAt (x:=z)).eventually
    (lift_translation Λ p (z:=toPlane.symm z) hx)] with w hw
  exact congrFun hw 0

/-- The coefficient of the pullback is the coefficient in the target
chart times the derivative of its coordinate along ℂ → ℂ/Λ. -/
theorem pullback_dz (p : Curve Λ) {z : ℂ} (hx : project Λ z ∈ (coord Λ p).source) :
    evalFrame (canonical (curveDim Λ)) (localFrame Λ p) (project Λ z) (form Λ) *
      deriv (fun w : ℂ ↦ coord Λ p (project Λ w) 0) z = 1 := by
  rw [local_form Λ p hx,(parameter_deriv Λ p hx).deriv,one_mul]

end ANNS.ChapterIII.ComplexGeometry.EllipticDifferential
