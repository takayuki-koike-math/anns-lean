module

public import ANNS.ChapterIII.PositiveMatrixCurrent
public import ANNS.ChapterIII.MatrixCurrentEquiv
public import ANNS.ChapterIII.Realize11

/-! # ANNS III.1.6. Reading (1,1) and top-degree distributions out of exterior tensors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000

namespace ANNS.ChapterIII.Bidegree.MeasureCoefficients

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open MeasureTheory Matrix Positivity OneOne
open scoped ComplexOrder ENNReal NNReal Matrix

variable {U : Opens (H n)} {μ ν : Measure (H n)} {f g : H n → ℂ}

open TensorProduct

variable {S : Field (Current U) n}

def oneline (S : Field (Current U) n) : Matrix (Fin n) (Fin n) (Current U) :=
  (coefficients 1 S).submatrix (singleIndex n) (singleIndex n)

theorem oneline_recover (hs : S ∈ forms (Current U) n 1 1) :
    matrixCurrent singleRow (oneline S) = S := by
  refine Eq.trans ?_ (matrixCurrent_recover hs)
  unfold matrixCurrent
  conv_rhs => rw [← Equiv.sum_comp (singleIndex n)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← Equiv.sum_comp (singleIndex n)]
  rfl

theorem oneline_hermitian (hs : S ∈ forms (Current U) n 1 1) :
    barField (barCurrent U) S = S ↔ HermitianCurrent (oneline S) := by
  have h := matrixCurrent_real (coefficients 1 S)
  rw [matrixCurrent_recover hs] at h
  rw [h]
  refine ⟨fun ht j k ↦ ht (singleIndex n j) (singleIndex n k),fun ht j k ↦ ?_⟩
  obtain ⟨j,rfl⟩ := (singleIndex n).surjective j
  obtain ⟨k,rfl⟩ := (singleIndex n).surjective k
  exact ht j k

theorem oneline_iff (hn : 1 ≤ n) (hs : S ∈ forms (Current U) n 1 1) :
    NonnegativeTests (n-1) S ↔ StrongDensity (oneline S) := by
  rw [remark_1_6_current_one hn, ← nonnegative_iff, oneline_recover hs]

theorem oneline_real (hn : 1 ≤ n) (hs : S ∈ forms (Current U) n 1 1)
    (hp : NonnegativeTests (n-1) S) : barField (barCurrent U) S = S := by
  rw [oneline_hermitian hs]
  apply PositiveLines.hermitian
  rw [← semipositive_iff_lines hn,← nonnegative_iff,oneline_recover hs]
  exact hp

theorem top_recover {M : Type} [AddCommGroup M] [Module ℂ M] {W : Field M n}
    (hw : W ∈ forms M n n n) :
    component (density n) W ⊗ₜ[ℂ] Bidegree.volume n = W := by
  rw [← formula_93 hw]
  simp only [full_monomial,← smul_tmul,map_sum,component_pure,density_volume,
    one_smul,TensorProduct.sum_tmul]

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
