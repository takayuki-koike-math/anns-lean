module

public import ANNS.ChapterI.CoordinatePrincipalSymbol
public import Mathlib.Algebra.Polynomial.Roots

/-! # Comparing leading coefficients in different finite fiber frames

Equality for every parameter implies equality of every coefficient after
any fixed linear change of fiber coordinates. This is the algebraic step
in the intrinsic principal-symbol proof; no asymptotic hypothesis is used.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Classical

namespace ANNS.PolynomialCoefficients

theorem matrix_naturality {r s : ℕ} (T : Matrix (Fin s) (Fin r) ℂ)
    (p : Fin r → Polynomial ℂ) (q : Fin s → Polynomial ℂ)
    (h : ∀ t : ℂ,T *ᵥ (fun b ↦ (p b).eval t)=fun a ↦ (q a).eval t) (m : ℕ) :
    T *ᵥ (fun b ↦ (p b).coeff m)=fun a ↦ (q a).coeff m := by
  funext a
  have he : (∑ b : Fin r,Polynomial.C (T a b)*p b)=q a := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Matrix.mulVec,dotProduct] using congrFun (h t) a
  simpa only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Matrix.mulVec,dotProduct]
    using congrArg (fun p : Polynomial ℂ ↦ p.coeff m) he

theorem linear_naturality {r s : ℕ} (L : (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ))
    (p : Fin r → Polynomial ℂ) (q : Fin s → Polynomial ℂ)
    (h : ∀ t : ℂ,L (fun b ↦ (p b).eval t)=fun a ↦ (q a).eval t) (m : ℕ) :
    L (fun b ↦ (p b).coeff m)=fun a ↦ (q a).coeff m := by
  have he (v : Fin r → ℂ) : (LinearMap.toMatrix' L) *ᵥ v=L v := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  have H := matrix_naturality (LinearMap.toMatrix' L) p q (fun t ↦ (he _).trans (h t)) m
  rwa [he] at H

end ANNS.PolynomialCoefficients
