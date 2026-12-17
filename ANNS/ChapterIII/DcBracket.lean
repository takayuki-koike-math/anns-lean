module

public import ANNS.ChapterIII.DcOne

/-! # ANNS III.1.16(ii). Formula (107) and the formula on constant vectors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Cartesian

open Complex Matrix VectorField Jet Set Filter Asymptotics Metric
open scoped Topology ContDiff Classical

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {x : E} {U V : E → E}

open scoped ComplexConjugate

theorem mini_exercise_1_16_ii {ρ : E → ℝ} (hρ : ContDiffAt ℝ 2 ρ x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    4 * Real.pi * ddc ρ x (U x) (V x) =
      - fderiv ℝ (fun y ↦ fderiv ℝ ρ y (I • V y)) x (U x)
      + fderiv ℝ (fun y ↦ fderiv ℝ ρ y (I • U y)) x (V x)
      + fderiv ℝ ρ x (I • lieBracket ℝ U V x) := by
  rw [bracket_dc hρ hU hV,smul_eq_mul,← mul_assoc,mul_neg,
    mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  ring

theorem ddc_second (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    (4 * Real.pi) • ddc f x u v = sndD f x v (I • u) - sndD f x u (I • v) := by
  have hb : lieBracket ℝ (fun _ ↦ u) (fun _ ↦ v) x = 0 := by simp [lieBracket]
  rw [bracket_dc hf (differentiableAt_const u) (differentiableAt_const v),hb,
    smul_zero,map_zero,sub_zero,eval_fderiv hf,eval_fderiv hf,smul_smul,mul_neg,
    mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero),neg_one_smul,neg_sub]

theorem ddc_eval {ρ : E → ℝ} (hρ : ContDiffAt ℝ 2 ρ x) (u v : E) :
    4 * Real.pi * ddc ρ x u v = sndD ρ x v (I • u) - sndD ρ x u (I • v) :=
  ddc_second hρ u v

theorem ddc_diag {ρ : E → ℝ} (hρ : ContDiffAt ℝ 2 ρ x) (u : E) :
    4 * Real.pi * ddc ρ x u (I • u) = sndD ρ x u u + sndD ρ x (I • u) (I • u) := by
  rw [ddc_eval hρ,smul_smul,I_mul_I,neg_one_smul]
  unfold sndD
  rw [map_neg,sub_neg_eq_add,add_comm]

theorem bracket_function (hf : ContDiffAt ℝ 2 f x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    fderiv ℝ f x (lieBracket ℝ U V x) =
      fderiv ℝ (fun z ↦ fderiv ℝ f z (V z)) x (U x)
      - fderiv ℝ (fun z ↦ fderiv ℝ f z (U z)) x (V x) := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  simp only [lieBracket,map_sub,fderiv_clm_apply hd hV,fderiv_clm_apply hd hU,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  rw [hf.isSymmSndFDerivAt (by simp) (V x) (U x)]
  abel

end ANNS.ChapterIII.Cartesian
