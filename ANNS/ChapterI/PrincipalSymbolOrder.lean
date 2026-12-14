module

public import ANNS.ChapterI.PrincipalSymbolCoverChange

/-! # A nonzero principal symbol prevents a lower-order description

The order bound comes from the actual oscillatory polynomial. It is valid
across different coordinate covers of the same bundle, and includes order
zero. No uniqueness of differential coefficients is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CoordinatePDE

theorem operatorPolynomial_above {n r k : ℕ} (A : Coefficients n r k)
    (f : (Fin n → ℝ) → ℂ) (s : (Fin n → ℝ) → Fin r → ℂ)
    (x : Fin n → ℝ) (a : Fin r) {m : ℕ} (hm : k < m) :
    (operatorPolynomial A f s x a).coeff m=0 := by
  simp only [operatorPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
  apply Finset.sum_eq_zero
  intro z _
  apply Finset.sum_eq_zero
  intro b _
  rw [OscillatoryJet.polynomial_coeff,OscillatoryJet.coefficient_above f (fun y ↦ s y b)
    ((SmoothPartials.canonicalWord z.2).map (Pi.basisFun ℝ (Fin n)))
    (by simp only [List.length_map,SmoothPartials.canonicalWord_length]; have := z.1.isLt; omega)]
  simp only [Pi.zero_apply,mul_zero]

theorem operatorPolynomial_degree {n r m : ℕ} (A : Coefficients n r m)
    (f : (Fin n → ℝ) → ℂ) (s : (Fin n → ℝ) → Fin r → ℂ) (x : Fin n → ℝ) (a : Fin r) :
    (operatorPolynomial A f s x a).natDegree ≤ m :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun _ hj ↦ operatorPolynomial_above A f s x a hj)

end ANNS.CoordinatePDE

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C D : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {m k : ℕ} (P : C.DifferentialOperator m) (Q : D.DifferentialOperator k)
    (hPQ : ∀ s,C.changeCover D (P.map s)=Q.map (C.changeCover D s)) (hkm : k < m)

include hPQ hkm in
theorem coordinateSymbol_zero_of_lower_order (f : M → ℂ)
    (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) ∞ f) (s : C.compatible)
    (j : C.Index) (l : D.Index) {x : M}
    (hj : x ∈ (C.chart j).source) (hl : x ∈ (D.chart l).source) (hfx : f x=0) :
    C.coordinateSymbol P j x (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℂ) f x) (C.glue s x)=0 := by
  let L := ((D.trivialization l).linearMapAt ℂ x).comp ((C.trivialization j).symmₗ ℂ x)
  have he (t : ℂ) : L (fun a ↦ (C.symbolPolynomial P f s j x a).eval t)=
      fun a ↦ (D.symbolPolynomial Q f (C.changeCover D s) l x a).eval t := by
    have hop : C.glue (P.map (C.exponentialMultiply f hf t s))=
        D.glue (Q.map (D.exponentialMultiply f hf t (C.changeCover D s))) := by
      rw [← C.changeCover_exponentialMultiply D f hf t s,← hPQ,C.changeCover_preserves_section D]
    change (D.trivialization l).linearMapAt ℂ x
      ((C.trivialization j).symmₗ ℂ x (fun a ↦ (C.symbolPolynomial P f s j x a).eval t))=_
    rw [C.symbolPolynomial_eval P f hf s j hj hfx t,hop,
      ← D.symbolPolynomial_eval Q f hf (C.changeCover D s) l hl hfx t]
    exact (D.trivialization l).linearMapAt_symmₗ (D.source_subset l hl) _
  have H := PolynomialCoefficients.linear_naturality L _ _ he m
  have H' := congrArg ((D.trivialization l).symmₗ ℂ x) H
  change (D.trivialization l).symmₗ ℂ x
    ((D.trivialization l).linearMapAt ℂ x ((C.trivialization j).symmₗ ℂ x _))=_ at H'
  rw [(D.trivialization l).symmₗ_linearMapAt (D.source_subset l hl),
    C.symbolPolynomial_top P f hf s j hj] at H'
  have hz (a : Fin r) : (D.symbolPolynomial Q f (C.changeCover D s) l x a).coeff m=0 :=
    CoordinatePDE.operatorPolynomial_above _ _ _ _ a hkm
  simpa only [hz,← Pi.zero_def,map_zero] using H'

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

include hPQ hkm in
theorem principalSymbol_zero_of_lower_order (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) : C.principalSymbol P x ξ=0 := by
  obtain ⟨f,hf,_,hfx,hdf⟩ := ManifoldSmoothGerms.exists_prescribed_differential x ξ
  apply LinearMap.ext
  intro v
  obtain ⟨s,hs⟩ := C.evaluation_surjective x v
  change C.glue s x=v at hs
  have H := C.coordinateSymbol_zero_of_lower_order D P Q hPQ hkm f hf s
    (C.covers x).choose (D.covers x).choose (C.covers x).choose_spec (D.covers x).choose_spec hfx
  rw [hdf,hs] at H
  exact H

include hPQ in
theorem order_le_of_symbol_ne_zero (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℂ) (hξ : C.principalSymbol P x ξ ≠ 0) : m ≤ k := by
  by_contra h
  exact hξ (C.principalSymbol_zero_of_lower_order D P Q hPQ (by omega) x ξ)

end ANNS.SmoothBundle.CoordinateCover
