module

public import ANNS.ChapterI.OscillatoryJetPolynomial
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Actual coordinate differential operators and their principal symbols

The operator uses the canonical multiindices of ANNS. Its symbol is a
linear endomorphism of the coefficient fiber, homogeneous of the declared
order. The declared order is an upper bound, allowing vanishing leading
coefficients and zero-dimensional or zero-rank cases.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Matrix
open scoped ContDiff Classical

namespace ANNS.CoordinatePDE
open SmoothPartials

abbrev JetIndex (n m : ℕ) := (j : Fin (m+1)) × MultiIndex n j.val

def monomial {n m : ℕ} (α : MultiIndex n m) (ξ : Fin n → ℂ) : ℂ := ∏ a,ξ a^(α.val a)

theorem monomial_homogeneous {n m : ℕ} (α : MultiIndex n m) (ξ : Fin n → ℂ) (t : ℂ) :
    monomial α (t • ξ)=t^m*monomial α ξ := by
  simp only [monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum,α.property]

variable {n r m : ℕ}

abbrev Coefficients (n r m : ℕ) := JetIndex n m → (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℂ

def applyOperator (A : Coefficients n r m) (s : (Fin n → ℝ) → Fin r → ℂ) (x : Fin n → ℝ) (a : Fin r) : ℂ :=
  ∑ z : JetIndex n m,∑ b : Fin r,A z x a b*coordinatePartial (Pi.basisFun ℝ (Fin n)) z.2 (fun y ↦ s y b) x

def symbolMatrix (A : Coefficients n r m) (x : Fin n → ℝ) (ξ : Fin n → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  ∑ α : MultiIndex n m,monomial α ξ • A ⟨Fin.last m,α⟩ x

def symbol (A : Coefficients n r m) (x : Fin n → ℝ) (ξ : Fin n → ℂ) : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
  (symbolMatrix A x ξ).toLin'

theorem symbol_apply (A : Coefficients n r m) (x : Fin n → ℝ) (ξ : Fin n → ℂ) (v : Fin r → ℂ) (a : Fin r) :
    symbol A x ξ v a=∑ α : MultiIndex n m,∑ b : Fin r,monomial α ξ*A ⟨Fin.last m,α⟩ x a b*v b := by
  simp only [symbol,Matrix.toLin'_apply,symbolMatrix,Matrix.sum_mulVec,Matrix.smul_mulVec]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem symbolMatrix_homogeneous (A : Coefficients n r m) (x : Fin n → ℝ) (ξ : Fin n → ℂ) (t : ℂ) :
    symbolMatrix A x (t • ξ)=t^m • symbolMatrix A x ξ := by
  simp only [symbolMatrix,monomial_homogeneous,mul_smul,Finset.smul_sum]

theorem symbol_homogeneous (A : Coefficients n r m) (x : Fin n → ℝ) (ξ : Fin n → ℂ) (t : ℂ) (v : Fin r → ℂ) :
    symbol A x (t • ξ) v=t^m • symbol A x ξ v := by
  simp only [symbol,symbolMatrix_homogeneous,Matrix.toLin'_apply,Matrix.smul_mulVec]

def operatorPolynomial (A : Coefficients n r m) (f : (Fin n → ℝ) → ℂ)
    (s : (Fin n → ℝ) → Fin r → ℂ) (x : Fin n → ℝ) (a : Fin r) : Polynomial ℂ :=
  ∑ z : JetIndex n m,∑ b : Fin r,Polynomial.C (A z x a b)*
    OscillatoryJet.polynomial f (fun y ↦ s y b) ((canonicalWord z.2).map (Pi.basisFun ℝ (Fin n))) x

theorem operatorPolynomial_eval (A : Coefficients n r m) {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {s : (Fin n → ℝ) → Fin r → ℂ} (hs : ∀ b,ContDiffOn ℝ ∞ (fun y ↦ s y b) U)
    {x : Fin n → ℝ} (hx : x ∈ U) (hfx : f x=0) (a : Fin r) (t : ℂ) :
    (operatorPolynomial A f s x a).eval t=applyOperator A (fun y b ↦ Complex.exp (t*f y)*s y b) x a := by
  simp only [operatorPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,applyOperator]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro b _
  rw [OscillatoryJet.partial_expansion_at_zero (Pi.basisFun ℝ (Fin n)) z.2 hU hf (hs b) t hx hfx]

theorem operatorPolynomial_top (A : Coefficients n r m) (f : (Fin n → ℝ) → ℂ)
    (s : (Fin n → ℝ) → Fin r → ℂ) (x : Fin n → ℝ) (a : Fin r) :
    (operatorPolynomial A f s x a).coeff m=
      symbol A x (fun i ↦ fderiv ℝ f x (Pi.basisFun ℝ (Fin n) i)) (s x) a := by
  simp only [operatorPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Fintype.sum_sigma]
  rw [Finset.sum_eq_single (Fin.last m)]
  · rw [symbol_apply]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro b _
    erw [OscillatoryJet.polynomial_multiindex_top (Pi.basisFun ℝ (Fin n)) α f (fun y ↦ s y b) x]
    unfold monomial
    ring
  · intro j _ hj
    have hjm : j.val < m := by
      have hne : j.val ≠ m := fun h ↦ hj (Fin.ext h)
      have := j.isLt
      omega
    apply Finset.sum_eq_zero
    intro α _
    apply Finset.sum_eq_zero
    intro b _
    rw [OscillatoryJet.polynomial_coeff,
      OscillatoryJet.coefficient_above f (fun y ↦ s y b) _ (by simpa only [List.length_map,canonicalWord_length] using hjm)]
    simp only [Pi.zero_apply,mul_zero]
  · exact fun hn ↦ (hn (Finset.mem_univ _)).elim

end ANNS.CoordinatePDE
