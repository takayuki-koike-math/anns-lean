module

public import ANNS.ChapterIII.ChartIntegrability

/-! # ANNS III.2.25. A scalar primitive for each of the two Wirtinger terms of the top density -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

open MeasureTheory

open Bidegree Bidegree.WithFrame Presentation
set_option maxRecDepth 4096

open TensorProduct
open scoped TensorProduct
variable {U : Opens (H 1)}

def letterDensity (s : Side) : Alg 1 →ₗ[ℂ] ℂ :=
  (Bidegree.density 1).comp (LinearMap.mulLeft ℂ (basisGen s 0))

def primitive (s : Side) : Local U →ₗ[ℂ] Scalar U :=
  (TensorProduct.rid ℂ (Scalar U)).toLinearMap.comp
    (TensorProduct.map LinearMap.id (letterDensity s))

theorem primitive_tmul (s : Side) (a : Scalar U) (w : Alg 1) :
    primitive s (a ⊗ₜ[ℂ] w) = letterDensity s w • a := by
  rw [primitive,LinearMap.comp_apply,map_tmul]
  exact TensorProduct.rid_tmul _ _

theorem primitive_at (s : Side) (u : Local U) (x : H 1) :
    (primitive s u).val x = letterDensity s (evaluate U x u) := by
  induction u using TensorProduct.inductionOn with
  | tmul a w =>
    rw [primitive_tmul,evaluate_basic,map_smul]
    exact mul_comm _ _
  | add u v hu hv =>
    rw [map_add,map_add,map_add,← hu,← hv]
    rfl

theorem primitive_partial (s : Side) (u : Local U) (x : H 1) :
    Bidegree.density 1 (evaluate U x (onForms U s u)) =
      (partialOp (direction U) s 0 (primitive s u)).val x := by
  induction u using TensorProduct.inductionOn with
  | tmul a w =>
    rw [onForms,derivative,derive_simple,Fin.sum_univ_one,evaluate_basic,map_smul,
      primitive_tmul,map_smul]
    exact mul_comm _ _
  | add u v hu hv =>
    rw [map_add,map_add,map_add,map_add,map_add,hu,hv]
    rfl

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
