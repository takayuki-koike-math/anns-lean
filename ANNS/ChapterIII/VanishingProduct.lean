module

public import ANNS.ChapterIII.SecondWirtinger

/-! # ANNS III.1.12(iii). Differentiating a continuous factor times a vanishing function -/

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

theorem mul_zero_continuous (hf : DifferentiableAt ℝ f x) (hz : f x = 0)
    (hg : ContinuousAt g x) :
    HasFDerivAt (fun z ↦ f z * g z) (g x • fderiv ℝ f x) x := by
  have h : (fun z ↦ g z - g x) =o[𝓝 x] fun _ ↦ (1:ℝ) :=
    (isLittleO_one_iff ℝ).mpr (by simpa using hg.tendsto.sub_const (g x))
  have h₁ : (fun z ↦ f z * (g z - g x)) =o[𝓝 x] fun z ↦ z - x := by
    have ht := hf.hasFDerivAt.isBigO_sub.norm_right.mul_isLittleO h
    simpa [hz] using ht
  have h₂ := hasFDerivAt_iff_isLittleO.mp (hf.hasFDerivAt.mul_const (g x))
  apply hasFDerivAt_iff_isLittleO.mpr
  refine (h₁.add h₂).congr_left ?_
  intro z
  ring

theorem D_mul_zero (hf : DifferentiableAt ℝ f x) (hz : f x = 0)
    (hg : ContinuousAt g x) (u : E) :
    D (fun z ↦ f z * g z) x u = D f x u * g x := by
  rw [D,(mul_zero_continuous hf hz hg).fderiv,D]
  simp only [smul_apply,smul_eq_mul]
  ring

theorem D_add_fun (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    D (fun y ↦ f y + g y) x u = D f x u + D g x u := by
  simp only [D, fderiv_fun_add hf hg,add_apply]
  ring

theorem Db_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    Db (fun y ↦ f y * g y) x u = Db f x u * g x + f x * Db g x u := by
  simp only [Db,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]
  ring

theorem Db_continuous (hf : ContDiffAt ℝ 1 f x) (v : E) :
    ContinuousAt (fun z ↦ Db f z v) x := by
  have hd := hf.continuousAt_fderiv (by simp)
  have ht (w : E) := hd.clm_apply (continuousAt_const (y := w))
  exact ((ht v).add (continuousAt_const.mul (ht (I • v)))).div_const _

/-- Equation (393). The factor g need only be C¹. -/
theorem formula_393 (hf : ContDiffAt ℝ 2 f x) (hz : f x = 0) (hg : ContDiffAt ℝ 1 g x)
    (u v : E) :
    levi (fun z ↦ g z * f z) x u v =
      g x * levi f x u v + D g x u * Db f x v + D f x u * Db g x v := by
  have hd := hf.differentiableAt (by norm_num)
  have he := hg.differentiableAt (by simp)
  have hh : (fun z ↦ Db (fun y ↦ g y * f y) z v) =ᶠ[𝓝 x]
      fun z ↦ g z * Db f z v + f z * Db g z v := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with z h₁ h₂
    rw [Db_mul (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by norm_num))]
    ring
  have hc := Db_continuous hg v
  have ht := (smooth_Db hf v).differentiableAt (by simp)
  rw [levi,D_congr hh,D_add_fun (f := fun z ↦ g z * Db f z v) (he.mul ht) (mul_zero_continuous hd hz hc).differentiableAt,
    D_mul he ht,D_mul_zero hd hz hc,levi]
  ring

end ANNS.ChapterIII.Levi
