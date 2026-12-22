module

public import ANNS.ChapterIII.InverseDensityComparison

/-! # ANNS III.2.113. Scalar Cauchy inequality for the finite exterior power -/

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

set_option maxRecDepth 4096

variable {F : Mat n}

theorem gram_cauchy (v u : Alg n) :
    ‖gram v u‖ ^ 2 ≤ (gram u u).re * (gram v v).re := by
  rw [gram_diag,gram_diag,Complex.ofReal_re,Complex.ofReal_re,mul_comm]
  unfold gram
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem metricGram_nonneg (hg : G.PosDef) (u : Alg n) : 0 ≤ metricGram G u u := by
  obtain ⟨B,_,e⟩ := formula_97 hg
  rw [normal_gram e]
  exact gram_nonneg _

end ANNS.ChapterIII.Bidegree.FiberHodge
