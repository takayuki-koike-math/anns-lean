module

public import ANNS.ChapterI.ExteriorProductUnit

/-! # Exterior multiplication by a one-form

The signed single-index formula is derived from the already proved shuffle
Leibniz identity and the degree-zero unit formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function ContinuousAlternatingMap

namespace ANNS.ScalarExteriorProduct
open ExteriorPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ}

def oneToLinear (b : Form E ℂ (Fin 1)) : E →L[ℝ] ℂ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).symm b

omit [FiniteDimensional ℝ E] in
theorem oneToLinear_apply (b : Form E ℂ (Fin 1)) (x : E) :
    oneToLinear b x=b (fun _ ↦ x) := rfl

theorem alternation_smul_one (a : Form E ℂ (Fin p)) (b : Form E ℂ (Fin 1)) :
    alternatizeUncurryFin ((oneToLinear b).smulRight a)=
      ((-1 : ℤ)^p) • wedge a b := by
  let g : E →L[ℝ] Form E (ℂ →L[ℂ] ℂ) (Fin 0) :=
    (constOfIsEmptyLIE ℝ E (ℂ →L[ℂ] ℂ) (Fin 0)).toContinuousLinearMap.comp
      (((ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ).comp (oneToLinear b))
  have hg : alternatizeUncurryFin g=dualize b := by
    apply ContinuousAlternatingMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    rw [alternatizeUncurryFin_apply]
    simp only [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_smul,Fin.sum_univ_zero,add_zero]
    change oneToLinear b (v 0)*z=b v*z
    rw [oneToLinear_apply]
    congr 2
    funext i
    exact congrArg v (by apply Fin.ext; omega)
  have hl : (wedgeFinRealCLM a).comp g=(oneToLinear b).smulRight a := by
    ext x v
    change wedgeFinRealCLM a (constOfIsEmpty ℝ E (Fin 0)
      ((ContinuousLinearMap.lsmul ℂ ℂ) (oneToLinear b x))) v=_
    rw [wedgeFin_const_zero]
    rfl
  have h := ExteriorPairing.alternation_wedge_right a g
  rw [hl,hg] at h
  exact h

theorem wedge_one_apply (a : Form E ℂ (Fin p)) (b : Form E ℂ (Fin 1))
    (v : Fin (p+1) → E) :
    wedge a b v=((-1 : ℤ)^p) •
      ∑ i : Fin (p+1),((-1 : ℤ)^i.val) • (oneToLinear b (v i)*a (i.removeNth v)) := by
  have h := congrArg (fun c : Form E ℂ (Fin (p+1)) ↦ ((-1 : ℤ)^p) • c v)
    (alternation_smul_one a b)
  simp only [alternatizeUncurryFin_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,smul_smul,← mul_pow,
    neg_mul_neg,one_mul,one_pow,one_smul] at h
  exact h.symm

end ANNS.ScalarExteriorProduct
