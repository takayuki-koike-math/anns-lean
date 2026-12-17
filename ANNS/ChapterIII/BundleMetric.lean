module

public import ANNS.ChapterIII.ChernGauge

/-! # ANNS III.2.20. Smooth positive Hermitian forms on the actual vector bundle. -/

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

open scoped ComplexOrder ComplexConjugate

namespace Display

variable {P} (a : P.Display)

def basisVector (x : X) (j : Fin r) := a.frame.write x (Pi.single j 1)

theorem basis_expand (x : X) (v : H r) :
    a.frame.write x v = ∑ j, (v j) • a.basisVector x j := by
  have he : v = ∑ j, (v j) • (Pi.single j 1 : H r) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg (a.frame.write x) he).trans (by simp only [map_sum,map_smul,basisVector])

end Display

/-- ANNS uses linearity in the first argument. Smoothness is tested on
the matrix entries for every holomorphic frame in every display. -/
structure Metric where
  form : ∀ x, V x →ₗ[ℂ] V x →ₗ⋆[ℂ] ℂ
  symm : ∀ x u v, form x u v = conj (form x v u)
  pos : ∀ x u, u ≠ 0 → 0 < form x u u
  smooth : ∀ (a : P.Display) (i j : Fin r),
    ContDiffOn ℝ ∞ (fun z ↦ form (a.e.symm z)
      (a.basisVector (a.e.symm z) i) (a.basisVector (a.e.symm z) j)) a.domain

namespace Metric

variable {P} (h : P.Metric)

def gram (a : P.Display) : Bidegree.WithFrame.Connection.Functions a.domain r r :=
  Matrix.of fun i j ↦ ofSmooth _ (h.smooth a i j)

theorem gram_apply (a : P.Display) (z : a.domain) (i j : Fin r) :
    (h.gram a i j).val z.val =
      h.form (a.e.symm z) (a.basisVector (a.e.symm z) i) (a.basisVector (a.e.symm z) j) :=
  (ofSmooth_eq _ (h.smooth a i j) z.property).eq_of_nhds

/-- M = transpose H = conjugate H. -/
def M (a : P.Display) : Bidegree.WithFrame.Connection.Functions a.domain r r :=
  (h.gram a)ᵀ

theorem M_bar (a : P.Display) (i j : Fin r) : h.M a i j = barScalar a.domain (h.gram a i j) := by
  apply scalar_ext
  intro z hz
  change (h.gram a j i).val z = conj ((h.gram a i j).val z)
  rw [h.gram_apply a ⟨z,hz⟩,h.gram_apply a ⟨z,hz⟩]
  exact h.symm _ _ _

def matrix (a : P.Display) := includeM a.domain r (h.M a)

theorem matrix_type (a : P.Display) : Typed 0 0 (h.matrix a) := includeM_degree _

theorem hermitian (a : P.Display) : adj (h.matrix a) = h.matrix a := by
  apply Matrix.ext
  intro i j
  rw [adj_apply,matrix,includeM_apply,includeM_apply,cbar_scalar,h.M_bar a i j]
  rfl

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
