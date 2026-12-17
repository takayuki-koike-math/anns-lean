module

public import ANNS.ChapterIII.BundleMetric

/-! # ANNS III.2.20. Positivity, the coordinate formula on any two vectors, and invertibility. -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

variable {P} (h : P.Metric)

open scoped ComplexOrder ComplexConjugate

theorem M_value (a : P.Display) (z : a.domain) (i j : Fin r) :
    evalM z r (h.M a) i j = h.form (a.e.symm z)
      (a.basisVector (a.e.symm z) j) (a.basisVector (a.e.symm z) i) :=
  h.gram_apply a z j i

theorem eval_hermitian (a : P.Display) (z : a.domain) :
    (evalM z r (h.M a)).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply,h.M_value,h.M_value]
  exact (h.symm _ _ _).symm

theorem frame_pair (a : P.Display) (z : a.domain) (u v : H r) :
    h.form (a.e.symm z) (a.frame.write (a.e.symm z) u) (a.frame.write (a.e.symm z) v) =
      star v ⬝ᵥ evalM z r (h.M a) *ᵥ u := by
  rw [a.basis_expand _ u,a.basis_expand _ v]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,map_smulₛₗ,
    smul_eq_mul,Finset.mul_sum,Matrix.mulVec,dotProduct,Pi.star_apply,h.M_value,Complex.star_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem eval_posDef (a : P.Display) (z : a.domain) : (evalM z r (h.M a)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (h.eval_hermitian a z)
  intro v hv
  rw [← h.frame_pair]
  refine h.pos _ _ (fun e ↦ hv ?_)
  have t := a.frame.read_write (a.valid (a.from_domain z.property)) v
  rwa [e,map_zero,eq_comm] at t

theorem unit (a : P.Display) : IsUnit (h.M a) :=
  (unit_matrix _).mpr fun z ↦ (h.eval_posDef a z).isUnit

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
