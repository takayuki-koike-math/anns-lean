module

public import ANNS.ChapterIII.MetricPositive
public import ANNS.ChapterIII.HermitianMetric

/-! # ANNS III.2.20. The unit Hermitian matrix in a local frame -/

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

namespace Display

variable {P} (a b c : P.Display)

open OneOne
open scoped ComplexOrder ComplexConjugate

def euclidean (x : X) : V x →ₗ[ℂ] V x →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦ h 1 (a.frame.read x u) (a.frame.read x v)
      map_add' := fun v w ↦ by rw [map_add, h_add_right]
      map_smul' := fun c v ↦ by rw [map_smul, h_right]; rfl }
  map_add' u v := by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, map_add, h_add_left]
  map_smul' c u := by ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, map_smul, h_left, smul_eq_mul, RingHom.id_apply]

theorem euclidean_symm (x : X) (u v : V x) :
    a.euclidean x u v = conj (a.euclidean x v u) :=
  h_symm (Matrix.PosDef.one).isHermitian _ _

theorem euclidean_nonneg (x : X) (u : V x) : 0 ≤ a.euclidean x u u :=
  h_semidef (Matrix.PosDef.one).posSemidef _

theorem euclidean_pos (hx : x ∈ a.base) (u : V x) (hu : u ≠ 0) : 0 < a.euclidean x u u := by
  refine h_positive Matrix.PosDef.one _ (fun e ↦ hu ?_)
  have ht := a.frame.write_read (a.valid hx) u
  rwa [e,map_zero,eq_comm] at ht

theorem euclidean_entry (x : X) (i j : Fin r) :
    a.euclidean x (b.basisVector x i) (b.basisVector x j) =
      ∑ k, a.coefficient b k i x * conj (a.coefficient b k j x) := by
  change h 1 _ _ = _
  rw [h_matrix,Matrix.one_mulVec]
  rfl

theorem euclidean_smooth {y : H b.dim} (hy : y ∈ b.domain) (ha : b.e.symm y ∈ a.base)
    (i j : Fin r) :
    ContDiffAt ℝ ∞ (fun z ↦ a.euclidean (b.e.symm z)
      (b.basisVector (b.e.symm z) i) (b.basisVector (b.e.symm z) j)) y := by
  simp only [euclidean_entry]
  refine ContDiffAt.sum fun k _ ↦ ?_
  have hd (l : Fin r) : ContDiffAt ℝ ∞ (a.coefficient b k l ∘ b.e.symm) y :=
    ((b.analytic hy (a.coefficient_good b k l ha (b.from_domain hy))).restrictScalars
      (𝕜 := ℝ)).contDiffAt
  exact (hd i).mul (Complex.conjCLE.contDiff.contDiffAt.comp y (hd j))

end Display

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
