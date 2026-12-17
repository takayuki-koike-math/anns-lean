module

public import ANNS.ChapterIII.RealBidegree
public import ANNS.ChapterIII.OneOneExterior

/-! # ANNS III.1.3–5. From exterior coordinates (94) to the alternating 2-form (95) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

open OneOne

variable {n : ℕ} {A : Mat n}

open NormalCoordinates

def singleIndex (n : ℕ) : Fin n ≃ Index 1 n where
  toFun i := OrderEmbedding.ofStrictMono (fun _ ↦ i) (by
    intro x y h
    exact (h.ne (Subsingleton.elim x y)).elim)
  invFun J := J 0
  left_inv _ := rfl
  right_inv J := RelEmbedding.ext fun i ↦ congrArg J (Subsingleton.elim 0 i)

theorem selector_single (i : Fin n) : selector (singleIndex n i) = singleRow i := rfl

theorem repr_single (A : Mat n) (i j : Fin n) :
    (exteriorBasis n).repr (ppForm singleRow A) (code (singleIndex n i) (singleIndex n j)) =
      A i j * I := by
  let B := A.submatrix (singleIndex n).symm (singleIndex n).symm
  have e : ppForm selector B = ppForm singleRow A := by
    unfold ppForm
    rw [← Equiv.sum_comp (singleIndex n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Equiv.sum_comp (singleIndex n)]
    simp [B,selector_single]
  rw [← e,repr_ppForm]
  simp [B]

theorem ppForm_single_injective (n : ℕ) :
    Function.Injective (ppForm (singleRow (n := n))) := by
  intro A B e
  ext i j
  exact mul_right_cancel₀ I_ne_zero (by rw [← repr_single,← repr_single,e])

theorem formula_95_real (A : Mat n) :
    barAlg n (ppForm singleRow A) = ppForm singleRow A ↔ A.IsHermitian := by
  rw [bar_ppForm,(ppForm_single_injective n).eq_iff]
  rfl

/-- Realize the (1,1) component of a complex exterior tensor on real tangent vectors. -/
def realize11 (v : Alg n) : FormConjugation.FormC (H n) 2 :=
  ∑ i : Fin n, ∑ j : Fin n,
    (exteriorBasis n).repr v (code (singleIndex n i) (singleIndex n j)) • basic i j

theorem realize11_ppForm (a : H n → Mat n) (x : H n) :
    realize11 (ppForm singleRow (a x)) = form a x := by
  simp only [realize11,repr_single,form,mul_comm I]

theorem realize11_apply (A : Mat n) (v : Fin 2 → H n) :
    realize11 (ppForm singleRow A) v = omega A (realIn (v 0)) (realIn (v 1)) := by
  rw [realize11_ppForm (fun _ ↦ A) 0]
  exact form_eval (fun _ ↦ A) _ v

end ANNS.ChapterIII.Bidegree
