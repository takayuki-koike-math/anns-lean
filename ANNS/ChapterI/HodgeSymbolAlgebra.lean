module

public import ANNS.ChapterI.ExteriorContractionSymbol

/-! # I.8.60: the algebra of the Hodge principal symbol

The actual exterior-multiplication/contraction anticommutator is minus
the covector-vector pairing. For a metric dual covector this is minus the
squared norm, in every form degree and for arbitrary normed coefficients.
Identification with a general bundle's Hodge-star-defined operator is separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ContinuousAlternatingMap

namespace ANNS.ExteriorSymbol

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def laplaceSymbol (ξ : E →L[ℝ] ℝ) (v : E) : (p : ℕ) →
    (E [⋀^Fin p]→L[ℝ] F) →L[ℂ] (E [⋀^Fin p]→L[ℝ] F)
  | 0 => -((contractionCLM v 0).comp (wedgeCLM ξ 0))
  | p+1 => -((contractionCLM v (p+1)).comp (wedgeCLM ξ (p+1))+
      (wedgeCLM ξ p).comp (contractionCLM v p))

theorem laplaceSymbol_apply (ξ : E →L[ℝ] ℝ) (v : E) (p : ℕ)
    (a : E [⋀^Fin p]→L[ℝ] F) : laplaceSymbol ξ v p a=-(ξ v) • a := by
  cases p with
  | zero =>
    change -(contractionCLM v 0 (wedge ξ a))= _
    rw [contraction_wedge_zero,neg_smul]
  | succ p =>
    change -(contractionCLM v (p+1) (wedge ξ a)+wedge ξ (contractionCLM v p a))= _
    rw [contraction_wedge_add,neg_smul]

theorem laplaceSymbol_eq (ξ : E →L[ℝ] ℝ) (v : E) (p : ℕ) :
    laplaceSymbol (F := F) ξ v p=-(ξ v) • ContinuousLinearMap.id ℂ (E [⋀^Fin p]→L[ℝ] F) := by
  apply ContinuousLinearMap.ext
  intro a
  exact laplaceSymbol_apply ξ v p a

def laplaceSymbolEquiv (ξ : E →L[ℝ] ℝ) (v : E) (h : ξ v ≠ 0) (p : ℕ) :
    (E [⋀^Fin p]→L[ℝ] F) ≃L[ℂ] (E [⋀^Fin p]→L[ℝ] F) where
  toLinearMap := (laplaceSymbol ξ v p).toLinearMap
  invFun a := (-(ξ v))⁻¹ • a
  left_inv a := by
    change (-(ξ v))⁻¹ • laplaceSymbol ξ v p a=a
    simp only [laplaceSymbol_apply,smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr h),one_smul]
  right_inv a := by
    change laplaceSymbol ξ v p ((-(ξ v))⁻¹ • a)=a
    simp only [laplaceSymbol_apply,smul_smul,mul_inv_cancel₀ (neg_ne_zero.mpr h),one_smul]
  continuous_toFun := (laplaceSymbol ξ v p).continuous
  continuous_invFun := continuous_const_smul _

theorem laplaceSymbol_bijective (ξ : E →L[ℝ] ℝ) (v : E) (h : ξ v ≠ 0) (p : ℕ) :
    Function.Bijective (laplaceSymbol (F := F) ξ v p) :=
  (laplaceSymbolEquiv ξ v h p).bijective

end ANNS.ExteriorSymbol

namespace ANNS.ExteriorSymbol
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

theorem metric_laplaceSymbol (v : E) (p : ℕ) :
    laplaceSymbol (F := F) (innerSL ℝ v) v p=
      -(‖v‖^2) • ContinuousLinearMap.id ℂ (E [⋀^Fin p]→L[ℝ] F) := by
  rw [laplaceSymbol_eq]
  congr 1
  exact congrArg Neg.neg (real_inner_self_eq_norm_sq v)

theorem metric_laplaceSymbol_bijective {v : E} (hv : v ≠ 0) (p : ℕ) :
    Function.Bijective (laplaceSymbol (F := F) (innerSL ℝ v) v p) := by
  apply laplaceSymbol_bijective
  change inner ℝ v v ≠ 0
  simpa only [real_inner_self_eq_norm_sq,ne_eq,pow_eq_zero_iff (by decide : 2 ≠ 0),
    norm_eq_zero] using hv

variable [CompleteSpace E]

def sharp (ξ : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm ξ

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem covector_sharp (ξ : E →L[ℝ] ℝ) : ξ (sharp ξ)=‖ξ‖^2 := by
  calc
    ξ (sharp ξ)=inner ℝ (sharp ξ) (sharp ξ) := InnerProductSpace.toDual_symm_apply.symm
    _=‖sharp ξ‖^2 := real_inner_self_eq_norm_sq _
    _=‖ξ‖^2 := by rw [sharp,(InnerProductSpace.toDual ℝ E).symm.norm_map]

theorem covector_laplaceSymbol (ξ : E →L[ℝ] ℝ) (p : ℕ) :
    laplaceSymbol (F := F) ξ (sharp ξ) p=
      -(‖ξ‖^2) • ContinuousLinearMap.id ℂ (E [⋀^Fin p]→L[ℝ] F) := by
  rw [laplaceSymbol_eq,covector_sharp]

theorem covector_laplaceSymbol_bijective {ξ : E →L[ℝ] ℝ} (hξ : ξ ≠ 0) (p : ℕ) :
    Function.Bijective (laplaceSymbol (F := F) ξ (sharp ξ) p) := by
  apply laplaceSymbol_bijective
  rw [covector_sharp]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)

theorem covector_laplaceSymbol_norm (ξ : E →L[ℝ] ℝ) (p : ℕ)
    (a : E [⋀^Fin p]→L[ℝ] F) :
    ‖laplaceSymbol ξ (sharp ξ) p a‖=‖ξ‖^2*‖a‖ := by
  rw [laplaceSymbol_apply,covector_sharp,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (sq_nonneg _)]

end ANNS.ExteriorSymbol
