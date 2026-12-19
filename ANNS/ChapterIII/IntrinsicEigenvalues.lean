module

public import ANNS.ChapterIII.SortedCoframe

/-! # ANNS III.2.109. Change of frame and continuity of the ordered spectrum, including at eigenvalue crossings -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open Matrix

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

variable {G R B : Mat n} {γ : Fin n → ℝ}

open OrderedEigenvalues
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem unitary_charpoly (e : OneOne.pull G B = 1) (R : Mat n) :
    (OneOne.pull R B).charpoly = ((Gᵀ)⁻¹ * Rᵀ).charpoly := by
  rw [OneOne.pull,Matrix.charpoly_transpose,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,
    adjoint_product e]

theorem relative_charpoly (hg : G.PosDef) (R : Mat n) :
    (relativeMatrix Rᵀ Gᵀ).charpoly = ((Gᵀ)⁻¹ * Rᵀ).charpoly := by
  have he := unitary_charpoly (normalizer_unit hg) R
  rwa [pull_normalizer hg,Matrix.charpoly_transpose] at he

theorem eigen_change {G' R' : Mat n}
    (hg : G.PosDef) (hr : R.IsHermitian) (hg' : G'.PosDef) (hr' : R'.IsHermitian)
    (he : OneOne.pull G B = G') (hrb : OneOne.pull R B = R') :
    eigen hg hr = eigen hg' hr' := by
  have ht : OneOne.pull G (B * normalizer G') = 1 := by
    rw [pull_mul,he,normalizer_unit hg']
  have hh : (relativeMatrix Rᵀ Gᵀ).charpoly =
      (relativeMatrix R'ᵀ G'ᵀ).charpoly := by
    rw [relative_charpoly hg,← unitary_charpoly ht,pull_mul,hrb,pull_normalizer hg',
      Matrix.charpoly_transpose]
  have heq : (relativeMatrix_isHermitian hr.transpose hg.transpose).eigenvalues₀ =
      (relativeMatrix_isHermitian hr'.transpose hg'.transpose).eigenvalues₀ := by
    rw [← List.ofFn_inj,← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,hh]
  exact funext fun i ↦ congrFun heq (revIdx n i)

theorem continuous_eigen {X : Type*} [TopologicalSpace X] {g f : X → Mat n}
    (hg : Continuous g) (hf : Continuous f)
    (hp : ∀ x, (g x).PosDef) (hr : ∀ x, (f x).IsHermitian) (i : Fin n) :
    Continuous (fun x ↦ eigen (hp x) (hr x) i) :=
  ChapterI.exercise_2 (fun x ↦ (f x)ᵀ) (fun x ↦ (g x)ᵀ)
    hf.matrix_transpose hg.matrix_transpose (fun x ↦ (hr x).transpose)
    (fun x ↦ (hp x).transpose) (revIdx n i)

end ANNS.ChapterIII.Bidegree.FiberHodge
