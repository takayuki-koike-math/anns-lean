module

public import ANNS.ChapterI.MultiIndexPartials
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The coefficient recursion in ANNS I.8.26

Repeated directional derivatives of `exp (t*f) * s` have the form
`exp (t*f)` times a polynomial in `t`. This module constructs its smooth
coefficients, proves their finite degree, and computes the highest one.
The next module identifies their polynomial with the actual derivatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped ContDiff Classical

namespace ANNS.OscillatoryJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coefficient (f s : E → ℂ) : List E → ℕ → E → ℂ
  | [],0 => s
  | [],_+1 => 0
  | v::w,0 => fun x ↦ fderiv ℝ (coefficient f s w 0) x v
  | v::w,j+1 => fun x ↦ fderiv ℝ (coefficient f s w (j+1)) x v+
      fderiv ℝ f x v*coefficient f s w j x

theorem coefficient_smooth {U : Set E} (hU : IsOpen U) {f s : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hs : ContDiffOn ℝ ∞ s U) (w : List E) (j : ℕ) :
    ContDiffOn ℝ ∞ (coefficient f s w j) U := by
  induction w generalizing j with
  | nil => cases j with
    | zero => exact hs
    | succ j => exact contDiffOn_const
  | cons v w ih =>
    have hd (j : ℕ) : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ (coefficient f s w j) x v) U :=
      ((ih j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    cases j with
    | zero => exact hd 0
    | succ j =>
      exact (hd (j+1)).add
        (((hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).mul (ih j))

theorem coefficient_above (f s : E → ℂ) (w : List E) {j : ℕ} (hj : w.length < j) :
    coefficient f s w j=0 := by
  induction w generalizing j with
  | nil => cases j with
    | zero => simp at hj
    | succ j => rfl
  | cons v w ih =>
    cases j with
    | zero => simp at hj
    | succ j =>
      have hwj : w.length < j := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj
      funext x
      simp only [coefficient,ih hwj,ih (hwj.trans (Nat.lt_succ_self j)),Pi.zero_def,fderiv_const_apply,
        zero_apply,mul_zero,add_zero]

def leading (f s : E → ℂ) (w : List E) (x : E) : ℂ :=
  (w.map (fun v ↦ fderiv ℝ f x v)).prod*s x

theorem coefficient_top (f s : E → ℂ) (w : List E) : coefficient f s w w.length=leading f s w := by
  induction w with
  | nil => funext x; simp [coefficient,leading]
  | cons v w ih =>
    funext x
    simp only [List.length_cons,coefficient,coefficient_above f s w (Nat.lt_succ_self w.length),
      Pi.zero_def,fderiv_const_apply,zero_apply,zero_add,ih,leading,List.map_cons,List.prod_cons,mul_assoc]

def polynomialValue (f s : E → ℂ) (w : List E) (t : ℂ) (x : E) : ℂ :=
  ∑ j ∈ Finset.range (w.length+1),t^j*coefficient f s w j x

theorem polynomialValue_smooth {U : Set E} (hU : IsOpen U) {f s : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hs : ContDiffOn ℝ ∞ s U) (w : List E) (t : ℂ) :
    ContDiffOn ℝ ∞ (polynomialValue f s w t) U :=
  ContDiffOn.sum (fun j _ ↦ contDiffOn_const.mul (coefficient_smooth hU hf hs w j))

theorem polynomialValue_nil (f s : E → ℂ) (t : ℂ) : polynomialValue f s [] t=s := by
  funext x
  simp [polynomialValue,coefficient]

end ANNS.OscillatoryJet
