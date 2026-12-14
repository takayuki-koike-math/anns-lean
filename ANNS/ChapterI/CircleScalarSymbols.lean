module

public import ANNS.ChapterI.CirclePrincipalSymbols
public import ANNS.ChapterI.PrincipalSymbolOrder

/-! # I.8.27 on actual circle sections and cotangent fibers

The scalar symbol and ellipticity criterion use the intrinsic symbol of
the constructed global differential operator. Lower terms do not enter.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.CircleOperators
open CircleSobolev CircleStandard
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def scalarCoefficients (m : ℕ) (a : Fin (m+1) → smoothCircle) : SmoothCoefficients 1 m :=
  fun j _ _ ↦ a j

theorem scalarOperator_coe (m : ℕ) (a : Fin (m+1) → smoothCircle) (f : smoothCircle) :
    smoothMatrixOperator 1 m (scalarCoefficients m a) (fun _ ↦ f) 0=smoothOperator m a f := by
  apply smoothCircle_ext_lift
  intro t
  rw [smoothMatrixOperator_coe,smoothOperator_coe]
  simp only [scalarCoefficients,Fin.sum_univ_one,applyOperator]

theorem scalarPrincipalSymbol (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (x : AddCircle (2*Real.pi)) (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ)
    (v : Fin 1 → ℂ) :
    (vectorBundleCover (2*Real.pi) 1).realPrincipalSymbol
      (differentialOperator 1 m (scalarCoefficients m a)) x ξ v=
        ((cotangentCoordinate (2*Real.pi) x ξ : ℂ)^m*(a (Fin.last m)).val x) • v := by
  funext i
  rw [realPrincipalSymbol_apply]
  simp only [scalarCoefficients,Fin.sum_univ_one,Pi.smul_apply,smul_eq_mul]
  exact congrArg (_*·) (congrArg v (Subsingleton.elim 0 i))

theorem scalar_elliptic_iff (m : ℕ) (a : Fin (m+1) → smoothCircle) :
    IntrinsicallyElliptic 1 m (scalarCoefficients m a) ↔ ∀ x,(a (Fin.last m)).val x ≠ 0 := by
  constructor
  · intro h x hx
    let ξ := (cotangentCoordinate (2*Real.pi) x).symm 1
    have hξ : ξ ≠ 0 := by
      intro hz
      have H := congrArg (cotangentCoordinate (2*Real.pi) x) hz
      exact one_ne_zero (by simpa only [ξ,ContinuousLinearEquiv.apply_symm_apply,map_zero] using H)
    have he := (h x ξ hξ).1 (a₁ := fun _ ↦ 1) (a₂ := 0)
    have hz : (fun _ : Fin 1 ↦ (1 : ℂ))=0 := he (by rw [scalarPrincipalSymbol,scalarPrincipalSymbol,hx]; simp)
    have H := congrFun hz 0
    exact one_ne_zero H
  · intro h x ξ hξ
    have ht : cotangentCoordinate (2*Real.pi) x ξ ≠ 0 :=
      fun hz ↦ hξ ((cotangentCoordinate_eq_zero_iff _ _ _).mp hz)
    let c : ℂ := (cotangentCoordinate (2*Real.pi) x ξ : ℂ)^m*(a (Fin.last m)).val x
    have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)) (h x)
    constructor
    · intro v w hvw
      rw [scalarPrincipalSymbol,scalarPrincipalSymbol] at hvw
      funext i
      exact mul_left_cancel₀ hc (congrFun hvw i)
    · intro w
      refine ⟨c⁻¹ • w,?_⟩
      rw [scalarPrincipalSymbol]
      change c • (c⁻¹ • w)=w
      rw [smul_smul,mul_inv_cancel₀ hc,one_smul]

theorem firstOrder_intrinsic_symbol (G H : smoothCircle) (x : AddCircle (2*Real.pi))
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) (v : Fin 1 → ℂ) :
    (vectorBundleCover (2*Real.pi) 1).realPrincipalSymbol
      (differentialOperator 1 1 (scalarCoefficients 1 ![H,G])) x ξ v=
        ((cotangentCoordinate (2*Real.pi) x ξ : ℂ)*G.val x) • v := by
  rw [scalarPrincipalSymbol]
  simp

theorem secondOrder_intrinsic_symbol (F G H : smoothCircle) (x : AddCircle (2*Real.pi))
    (ξ : TangentSpace 𝓘(ℝ,Fin 1 → ℝ) x →L[ℝ] ℝ) (v : Fin 1 → ℂ) :
    (vectorBundleCover (2*Real.pi) 1).realPrincipalSymbol
      (differentialOperator 1 2 (scalarCoefficients 2 ![H,G,F])) x ξ v=
        ((cotangentCoordinate (2*Real.pi) x ξ : ℂ)^2*F.val x) • v := by
  rw [scalarPrincipalSymbol]
  rfl

theorem scalar_lower_order_maps (G H : smoothCircle) :
    (differentialOperator 1 2 (scalarCoefficients 2 ![H,G,0])).map=
      (differentialOperator 1 1 (scalarCoefficients 1 ![H,G])).map := by
  apply LinearMap.ext
  intro s
  obtain ⟨f,rfl⟩ := (vectorSmoothFamilyEquiv 1 (vectorBundleCover (2*Real.pi) 1)).surjective s
  change sectionOperator 1 2 _ (vectorSmoothFamily 1 (vectorBundleCover (2*Real.pi) 1) f)=
    sectionOperator 1 1 _ (vectorSmoothFamily 1 (vectorBundleCover (2*Real.pi) 1) f)
  rw [sectionOperator_family,sectionOperator_family]
  apply congrArg (vectorSmoothFamily 1 (vectorBundleCover (2*Real.pi) 1))
  funext i
  apply smoothCircle_ext_lift
  intro t
  rw [smoothMatrixOperator_coe,smoothMatrixOperator_coe]
  simp [scalarCoefficients,Fin.sum_univ_succ]

/-- A nonzero leading coefficient gives the exact order, for every other cover. -/
theorem scalar_exact_order (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∃ x,(a (Fin.last m)).val x ≠ 0)
    (D : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (CircleStandard.VectorBundle (2*Real.pi) 1))
    {k : ℕ} (Q : D.DifferentialOperator k)
    (hPQ : ∀ s,(vectorBundleCover (2*Real.pi) 1).changeCover D
      ((differentialOperator 1 m (scalarCoefficients m a)).map s)=
        Q.map ((vectorBundleCover (2*Real.pi) 1).changeCover D s)) : m ≤ k := by
  obtain ⟨x,hx⟩ := ha
  let ξ := (cotangentCoordinate (2*Real.pi) x).symm 1
  apply (vectorBundleCover (2*Real.pi) 1).order_le_of_symbol_ne_zero D
    (differentialOperator 1 m (scalarCoefficients m a)) Q hPQ x (Complex.ofRealCLM.comp ξ)
  intro hz
  have H := congrArg (fun L : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) ↦ L (fun _ ↦ 1) 0) hz
  change ((vectorBundleCover (2*Real.pi) 1).realPrincipalSymbol
    (differentialOperator 1 m (scalarCoefficients m a)) x ξ (fun _ ↦ 1)) 0=0 at H
  rw [scalarPrincipalSymbol] at H
  apply hx
  simpa only [ξ,ContinuousLinearEquiv.apply_symm_apply,Complex.ofReal_one,one_pow,one_mul,
    Pi.smul_apply,smul_eq_mul,mul_one] using H

end ANNS.CircleOperators
