module

public import ANNS.ChapterIII.ExteriorConjugation
public import ANNS.ChapterIII.ExteriorFrame

/-! # ANNS III.1. The sign in the conjugate of (94) and uniqueness of its coefficients -/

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

open Set.powersetCard
variable {n p q : ℕ}

theorem bar_hol (r : Fin p → H n) :
    barAlg n (word .hol r) = word .anti (fun j ↦ conj (r j)) := by
  simp only [word,ιMulti_apply, map_list_prod,List.map_ofFn,
    Function.comp_def,barAlg_ι,exchange_hol]

theorem bar_anti (r : Fin p → H n) :
    barAlg n (word .anti r) = word .hol (fun j ↦ conj (r j)) := by
  simp only [word,ιMulti_apply, map_list_prod,List.map_ofFn,
    Function.comp_def,barAlg_ι,exchange_anti]

theorem bar_pair (r s : Fin p → H n) : barAlg n (pair r s) = pair s r := by
  rw [pair,barAlg_smul,map_mul,bar_hol,bar_anti,word_comm .anti .hol,
    smul_smul,map_pow,← mul_pow,Complex.conj_I,neg_mul_neg,mul_one]
  simp only [starRingEnd_self_apply,pair]

variable {κ : Type} [Fintype κ]

theorem bar_ppForm (R : κ → Matrix (Fin p) (Fin n) ℂ) (a : Matrix κ κ ℂ) :
    barAlg n (ppForm R a) = ppForm R aᴴ := by
  simp only [ppForm,map_sum,barAlg_smul,bar_pair,Matrix.conjTranspose_apply,star_def]
  rw [Finset.sum_comm]

theorem selector_conj (J : Index p n) :
    (fun j ↦ conj ((selector J).row j)) = (selector J).row := by
  funext i
  rw [selector_row]
  exact congrFun (basis_conj n) (J i)

theorem pair_selector (J K : Index p n) :
    pair (selector J).row (selector K).row = I ^ (p*p) • monomial J K := by
  rw [pair,selector_conj,monomial]

theorem repr_ppForm (a : Matrix (Index p n) (Index p n) ℂ) (J K : Index p n) :
    (exteriorBasis n).repr (ppForm selector a) (code J K) = a J K * I^(p*p) := by
  simp [ppForm,pair_selector,monomial_basis,Finsupp.single_apply,code_eq,ite_and]

theorem ppForm_injective (p n : ℕ) :
    Function.Injective (ppForm (selector (n := n) (p := p))) := by
  intro a b hab
  ext J K
  exact mul_right_cancel₀ (pow_ne_zero (p*p) I_ne_zero)
    (by rw [← repr_ppForm,← repr_ppForm,hab])

theorem formula_94_real (a : Matrix (Index p n) (Index p n) ℂ) :
    barAlg n (ppForm selector a) = ppForm selector a ↔ a.IsHermitian := by
  rw [bar_ppForm,(ppForm_injective p n).eq_iff]
  rfl

end ANNS.ChapterIII.Bidegree
