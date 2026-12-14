module

public import ANNS.ChapterI.OscillatoryJetExpansion
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Genuine polynomial and canonical multiindex form of I.8.26

The coefficient of the maximal allowed degree, including when it vanishes,
is exactly the monomial in `df` times the section value. Keeping that degree
separate from `natDegree` also covers symbols that vanish at a point.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped ContDiff Classical

namespace ANNS.OscillatoryJet
open SmoothPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def polynomial (f s : E → ℂ) (w : List E) (x : E) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (w.length+1),Polynomial.monomial j (coefficient f s w j x)

theorem polynomial_eval (f s : E → ℂ) (w : List E) (x : E) (t : ℂ) :
    (polynomial f s w x).eval t=polynomialValue f s w t x := by
  simp only [polynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial,polynomialValue,mul_comm]

theorem polynomial_coeff (f s : E → ℂ) (w : List E) (x : E) (j : ℕ) :
    (polynomial f s w x).coeff j=coefficient f s w j x := by
  simp only [polynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial_apply]
  by_cases hj : j < w.length+1
  · simp [Finset.mem_range,hj]
  · have hz := coefficient_above f s w (j := j) (by omega)
    simp [Finset.mem_range,hj,hz]

theorem polynomial_degree (f s : E → ℂ) (w : List E) (x : E) :
    (polynomial f s w x).natDegree ≤ w.length := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [polynomial_coeff,coefficient_above f s w hj]
  rfl

theorem polynomial_top_coeff (f s : E → ℂ) (w : List E) (x : E) :
    (polynomial f s w x).coeff w.length=leading f s w x := by
  rw [polynomial_coeff,coefficient_top]

theorem canonical_product {n m : ℕ} (α : MultiIndex n m) (v : Fin n → ℂ) :
    ((canonicalWord α).map v).prod=∏ a : Fin n,v a^(α.val a) := by
  rw [Finset.prod_list_map_count]
  calc
    _ = ∏ a : Fin n,v a^((canonicalWord α).count a) := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro a _ ha
      have hc : (canonicalWord α).count a=0 := List.count_eq_zero_of_not_mem
        (fun hh ↦ ha (List.mem_toFinset.mpr hh))
      rw [hc,pow_zero]
    _ = _ := by simp only [canonicalWord_count]

theorem polynomial_multiindex_top {n m : ℕ} (b : Fin n → E) (α : MultiIndex n m)
    (f s : E → ℂ) (x : E) :
    (polynomial f s ((canonicalWord α).map b) x).coeff m=
      (∏ a : Fin n,(fderiv ℝ f x (b a))^(α.val a))*s x := by
  have hw : ((canonicalWord α).map b).length=m := by simp only [List.length_map,canonicalWord_length]
  calc
    _ = (polynomial f s ((canonicalWord α).map b) x).coeff
        ((canonicalWord α).map b).length := congrArg _ hw.symm
    _ = _ := by
      rw [polynomial_top_coeff,leading,List.map_map,canonical_product]
      rfl

theorem partial_expansion {n m : ℕ} (b : Fin n → E) (α : MultiIndex n m)
    {U : Set E} (hU : IsOpen U) {f s : E → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hs : ContDiffOn ℝ ∞ s U) (t : ℂ) {x : E} (hx : x ∈ U) :
    coordinatePartial b α (fun y ↦ Complex.exp (t*f y)*s y) x=
      Complex.exp (t*f x)*(polynomial f s ((canonicalWord α).map b) x).eval t := by
  rw [polynomial_eval]
  exact word_expansion hU hf hs _ t hx

theorem partial_expansion_at_zero {n m : ℕ} (b : Fin n → E) (α : MultiIndex n m)
    {U : Set E} (hU : IsOpen U) {f s : E → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hs : ContDiffOn ℝ ∞ s U) (t : ℂ) {x : E} (hx : x ∈ U) (hfx : f x=0) :
    coordinatePartial b α (fun y ↦ Complex.exp (t*f y)*s y) x=
      (polynomial f s ((canonicalWord α).map b) x).eval t := by
  rw [partial_expansion b α hU hf hs t hx,hfx,mul_zero,Complex.exp_zero,one_mul]

end ANNS.OscillatoryJet
