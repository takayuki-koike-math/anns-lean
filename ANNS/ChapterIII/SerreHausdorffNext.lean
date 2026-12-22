module

public import ANNS.ChapterIII.SerreTransposedRange

/-! # ANNS III.2.132. The next ordinary cohomology detects the kernel in the current degree -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology Function Set

variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, UniformSpace (F n)] [∀ n, IsUniformAddGroup (F n)]
    [∀ n, PolynormableSpace ℂ (F n)] [∀ n, ContinuousSMul ℂ (F n)] [∀ n,T2Space (F n)]
    [∀ n, CompleteSpace (F n)] [∀ n, FirstCountableTopology (F n)]
    [∀ n, Module ℝ (F n)] [∀ n, IsScalarTower ℝ ℂ (F n)] [∀ n, ContinuousSMul ℝ (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)
    (j : ℕ)

theorem transpose_iff_next :
    ExactTranspose D j ↔ T2Space (Group D h (j+1)) := by
  rw [exactTranspose_iff,t2_succ,Frechet.closed_range_iff_closed_transpose]
  constructor
  · intro e
    rw [e]
    exact DualPair.weakAnnihilator_closed _
  · intro hc
    rw [← DualPair.closure_transpose_range]
    apply le_antisymm (Submodule.le_topologicalClosure _)
    exact Submodule.topologicalClosure_minimal _ le_rfl hc

theorem duality_bijective_iff :
    Bijective (duality D h j) ↔ T2Space (Group D h (j+1)) := by
  change Injective _ ∧ Surjective _ ↔ _
  rw [and_iff_left (duality_surjective D h j),duality_injective_iff,transpose_iff_next D h j]

end ANNS.ChapterIII.DolbeaultQuotient
