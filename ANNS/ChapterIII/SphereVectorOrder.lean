module

public import ANNS.ChapterIII.SphereVectorZero
public import Mathlib.Analysis.Analytic.Order

/-! # ANNS v1.2 p.517, III.2.178. The analytic order in the infinity chart -/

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

def infinityCoefficient (z : ℂ) : ℂ :=
  evalFrame (Tangent.bundle b) (frameAt b e 1) (parameter e 1 z) (field b e)

theorem order_two : analyticOrderAt (infinityCoefficient b e) 0 = 2 := by
  have h : infinityCoefficient b e = -((id : ℂ → ℂ) ^ 2) :=
    funext (coefficient_at_infinity b e)
  rw [h,analyticOrderAt_neg,analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]
  norm_num

theorem affine_order (z : ℂ) :
    analyticOrderAt (fun t : ℂ ↦
      evalFrame (Tangent.bundle b) (frameAt b e 0) (parameter e 0 t) (field b e)) z = 0 := by
  have h : (fun t : ℂ ↦
      evalFrame (Tangent.bundle b) (frameAt b e 0) (parameter e 0 t) (field b e)) =
      (fun _ ↦ (1:ℂ)) := funext (fun t ↦ affine_value b e (parameter_mem e 0 t))
  rw [h]
  simp

theorem zeros :
    {y | ev (Tangent.bundle b) y (field b e) = 0} = {infinity e} := by
  ext y
  exact zero_iff b e

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
