module

public import ANNS.ChapterIII.WirtingerProducts

/-! # ANNS III.1.11. Second Wirtinger derivatives of C² functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Levi

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x : E}

/-- The real second derivative, evaluated in the displayed order. -/
def second (f : E → ℂ) (x u v : E) := fderiv ℝ (fderiv ℝ f) x u v

/-- Wirtinger derivative of the antiholomorphic derivative. -/
def levi (f : E → ℂ) (x u v : E) := D (fun z ↦ Db f z v) x u

theorem contDiff_direction (hf : ContDiffAt ℝ 2 f x) (v : E) :
    ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem smooth_D (hf : ContDiffAt ℝ 2 f x) (v : E) :
    ContDiffAt ℝ 1 (fun y ↦ D f y v) x :=
  ((contDiff_direction hf v).sub
    (contDiffAt_const.mul (contDiff_direction hf (I • v)))).div_const _

theorem smooth_Db (hf : ContDiffAt ℝ 2 f x) (v : E) :
    ContDiffAt ℝ 1 (fun y ↦ Db f y v) x :=
  ((contDiff_direction hf v).add
    (contDiffAt_const.mul (contDiff_direction hf (I • v)))).div_const _

theorem second_symm (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    second f x u v = second f x v u :=
  hf.isSymmSndFDerivAt (by simp) u v

theorem second_eval (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) x u = second f x u v := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp [second]

theorem fderiv_Db (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y ↦ Db f y v) x u = (second f x u v + I * second f x u (I • v)) / 2 := by
  have hd (w : E) := (contDiff_direction hf w).differentiableAt (by simp)
  have h := ((hd v).hasFDerivAt.add
    ((hd (I • v)).hasFDerivAt.const_mul I)).mul_const (2:ℂ)⁻¹
  have h' := h.fderiv
  simp only [Pi.add_apply,← div_eq_mul_inv] at h'
  unfold Db
  rw [h']
  simp only [smul_apply,add_apply,smul_eq_mul,second_eval hf]
  ring

theorem levi_formula (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    levi f x u v = (second f x u v + second f x (I • u) (I • v) +
      I * (second f x u (I • v) - second f x (I • u) v)) / 4 := by
  rw [levi,D,fderiv_Db hf,fderiv_Db hf]
  linear_combination -(second f x (I • u) (I • v)) / 4 * I_sq

theorem levi_diag (hf : ContDiffAt ℝ 2 f x) (v : E) :
    levi f x v v = (second f x v v + second f x (I • v) (I • v)) / 4 := by
  rw [levi_formula hf,second_symm hf v (I • v)]
  ring

end ANNS.ChapterIII.Levi
