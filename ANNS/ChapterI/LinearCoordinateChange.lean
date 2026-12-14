module

public import ANNS.ChapterI.LinearLeadingCoefficient
public import Mathlib.Algebra.MvPolynomial.Monad

/-! # Linear coordinate changes for Noether normalization -/

@[expose] public noncomputable section

namespace ANNS.LinearNormalization

open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- A triangular linear substitution, scaling the first coordinate. -/
def coordinateMap (c : Fin (n + 1) → K) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  aeval (Fin.cons (c 0 • X 0) (fun i => X i.succ + c i.succ • X 0))

/-- Coefficients of the inverse triangular substitution. -/
def inverseCoefficients (c : Fin (n + 1) → K) : Fin (n + 1) → K :=
  Fin.cons (c 0)⁻¹ (fun i => -(c i.succ / c 0))

theorem coordinateMap_inverse (c : Fin (n + 1) → K) (hc : c 0 ≠ 0) :
    (coordinateMap c).comp (coordinateMap (inverseCoefficients c)) = AlgHom.id _ _ := by
  ext i
  cases i using Fin.cases with
  | zero => simp [coordinateMap, inverseCoefficients, smul_smul, hc]
  | succ i =>
    simp [coordinateMap, inverseCoefficients, smul_smul, div_mul_cancel₀ _ hc,
      neg_smul]

theorem inverse_coordinateMap (c : Fin (n + 1) → K) (hc : c 0 ≠ 0) :
    (coordinateMap (inverseCoefficients c)).comp (coordinateMap c) = AlgHom.id _ _ := by
  ext i
  cases i using Fin.cases with
  | zero => simp [coordinateMap, inverseCoefficients, smul_smul, hc]
  | succ i => simp [coordinateMap, inverseCoefficients, smul_smul, div_eq_mul_inv, neg_smul]

/-- An actual algebra automorphism, provided the first slope is nonzero. -/
def coordinateEquiv (c : Fin (n + 1) → K) (hc : c 0 ≠ 0) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom (coordinateMap c) (coordinateMap (inverseCoefficients c))
    (coordinateMap_inverse c hc) (inverse_coordinateMap c hc)

/-- The leading homogeneous part of a nonzero polynomial is nonzero. -/
theorem top_component_ne_zero {σ : Type*} (f : MvPolynomial σ K) (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  classical
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
    (fun d => d.degree)
  have he' : d.degree = f.totalDegree := he.symm
  intro hz
  have := congrArg (fun p : MvPolynomial σ K => p.coeff d) hz
  simp [coeff_homogeneousComponent, he', mem_support_iff.mp hd] at this

/-- Over an infinite field, the top component has a nonzero value with first coordinate nonzero. -/
theorem exists_good_direction [Infinite K] (f : MvPolynomial (Fin (n + 1)) K) (hf : f ≠ 0) :
    ∃ c : Fin (n + 1) → K, c 0 ≠ 0 ∧ eval c (homogeneousComponent f.totalDegree f) ≠ 0 := by
  by_contra! h
  have hh := (homogeneousComponent_isHomogeneous f.totalDegree f).mul
    (isHomogeneous_X (R := K) (0 : Fin (n + 1)))
  have hz : homogeneousComponent f.totalDegree f * X 0 = 0 :=
    hh.eq_zero_of_forall_eval_eq_zero (by
      intro c
      by_cases hc : c 0 = 0
      · simp [hc]
      · simp [h c hc])
  exact (mul_ne_zero (top_component_ne_zero f hf) (X_ne_zero (0 : Fin (n + 1)))) hz

/-- The univariate forms obtained after separating the first variable. -/
def coordinatePolynomials (c : Fin (n + 1) → K) :
    Fin (n + 1) → Polynomial (MvPolynomial (Fin n) K) :=
  Fin.cons (Polynomial.C (C (c 0)) * Polynomial.X)
    (fun i => Polynomial.C (X i) + Polynomial.C (C (c i.succ)) * Polynomial.X)

theorem coordinatePolynomials_degree (c : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (coordinatePolynomials c i).natDegree ≤ 1 := by
  cases i using Fin.cases with
  | zero => simpa [coordinatePolynomials] using
      Polynomial.natDegree_C_mul_X_pow_le (C (c 0)) 1
  | succ i =>
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · simpa using Polynomial.natDegree_C_mul_X_pow_le (C (c i.succ)) 1

theorem coordinatePolynomials_coeff_one (c : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (coordinatePolynomials c i).coeff 1 = C (c i) := by
  cases i using Fin.cases <;> simp [coordinatePolynomials]

/-- Separating the first variable commutes with the chosen substitution. -/
theorem finSucc_coordinateMap (c : Fin (n + 1) → K) (f : MvPolynomial (Fin (n + 1)) K) :
    finSuccEquiv K n (coordinateMap c f) =
      eval₂Hom (Polynomial.C.comp C) (coordinatePolynomials c) f := by
  have h : (finSuccEquiv K n).toAlgHom.comp (coordinateMap c) =
      aeval (coordinatePolynomials c) := by
    ext i : 1
    cases i using Fin.cases <;>
      simp [coordinateMap, coordinatePolynomials, MvPolynomial.smul_eq_C_mul,
        finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    all_goals exact (finSuccEquiv K n).commutes _
  exact DFunLike.congr_fun h f

/-- A good linear direction gives an invertible leading coefficient. -/
theorem coordinate_leadingCoeff_isUnit (f : MvPolynomial (Fin (n + 1)) K)
    (c : Fin (n + 1) → K) (hc : eval c (homogeneousComponent f.totalDegree f) ≠ 0) :
    IsUnit (finSuccEquiv K n (coordinateMap c f)).leadingCoeff := by
  rw [finSucc_coordinateMap]
  have hd := substituted_degree C (coordinatePolynomials c) (coordinatePolynomials_degree c) f
  have he := substituted_top_coeff C (coordinatePolynomials c) (coordinatePolynomials_degree c) f
  simp only [coordinatePolynomials_coeff_one] at he
  have he' :
      ((eval₂Hom (Polynomial.C.comp C) (coordinatePolynomials c)) f).coeff f.totalDegree =
        C (eval c (homogeneousComponent f.totalDegree f)) := by
    rw [he]
    exact (eval₂_comp_left C (RingHom.id K) c _).symm
  have hn : C (eval c (homogeneousComponent f.totalDegree f)) ≠ (0 : MvPolynomial (Fin n) K) :=
    fun hz => hc (by simpa using congrArg constantCoeff hz)
  have hd' := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd (he' ▸ hn)
  rw [Polynomial.leadingCoeff, hd', he']
  exact hc.isUnit.map C

end ANNS.LinearNormalization
