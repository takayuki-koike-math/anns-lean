module

public import ANNS.ChapterIII.NakanoCountingSlots

/-! # ANNS III.2.109. Sum of the eigenvalues in the two occupied sets minus the full trace -/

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

set_option maxRecDepth 4096

def chargeOf (γ : Fin n → ℝ) (S : Idx n) : ℝ :=
  (∑ i ∈ leftIndices S,γ i) + (∑ i ∈ rightIndices S,γ i) - ∑ i,γ i

theorem diagonal_eigenvector (γ : Fin n → ℝ) (S : Idx n) :
    lineOperator 1 (diag γ) (blade S) = (chargeOf γ S : ℂ) • blade S := by
  simp only [lineOperator_diag,eh,ea,ch,ca,occupation,hol,anti]
  simp only [chargeOf,leftIndices,rightIndices,Finset.sum_filter,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
    Finset.sum_smul,sub_smul,add_smul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

def selected (γ : Fin n → ℝ) (J : Index p n) : ℝ := ∑ i, γ (J i)

theorem sum_selected (γ : Fin n → ℝ) (J : Index p n) :
    ∑ i ∈ (ofFinEmbEquiv J).val,γ i = selected γ J := by
  change ∑ i ∈ Finset.univ.map J.toEmbedding,γ i = _
  rw [Finset.sum_map]
  rfl

theorem chargeOf_code (γ : Fin n → ℝ) (J : Index p n) (K : Index q n) :
    chargeOf γ (code J K) = selected γ J + selected γ K - ∑ i,γ i := by
  rw [chargeOf,left_code,right_code,sum_selected,sum_selected]

theorem diagonal_monomial (γ : Fin n → ℝ) (J : Index p n) (K : Index q n) :
    lineOperator 1 (diag γ) (monomial J K) =
      ((selected γ J + selected γ K - ∑ i,γ i : ℝ) : ℂ) • monomial J K := by
  rw [monomial_basis,← chargeOf_code]
  exact diagonal_eigenvector _ _

theorem chargeOf_top (γ : Fin n → ℝ) (J : Index n n) (K : Index q n) :
    chargeOf γ (code J K) = selected γ K := by
  rw [chargeOf_code,full_unique J]
  have he : selected γ (fullIndex n) = ∑ i,γ i := rfl
  rw [he,add_sub_cancel_left]

end ANNS.ChapterIII.Bidegree.FiberHodge
