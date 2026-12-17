module

public import ANNS.ChapterIII.OneFormBracket
public import ANNS.ChapterIII.DifferentialC

/-! # ANNS III.1.16(i). The normalized real one-form dᶜ and the Wirtinger operators -/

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

def rot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : E →L[ℝ] E :=
  (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

def dcLinear (f : E → F) (x : E) : E →L[ℝ] F :=
  (-(4 * Real.pi)⁻¹:ℝ) • (fderiv ℝ f x).comp (rot E)

def ddc (f : E → F) (x u v : E) : F := extDeriv (asOne ∘ dcLinear f) x ![u,v]

theorem dcLinear_apply (f : E → F) (x u : E) :
    dcLinear f x u = (-(4 * Real.pi)⁻¹:ℝ) • fderiv ℝ f x (I • u) := rfl

theorem mini_exercise_1_16_i (f : E → ℂ) (x u : E) :
    Bidegree.dcScale * (Wirtinger.D f x u - Wirtinger.Db f x u) =
      dcLinear f x u := by
  rw [Bidegree.dcScale_eq,dcLinear_apply,real_smul,ofReal_neg,ofReal_inv,ofReal_mul,
    ofReal_ofNat,Wirtinger.D,Wirtinger.Db]
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination 2 * (fderiv ℝ f x (I • u)) * I_sq

theorem diff_dc (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (dcLinear f) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  exact (hd.clm_comp (differentiableAt_const (rot E))).const_smul (-(4 * Real.pi)⁻¹:ℝ)

theorem diff_rotated (hf : ContDiffAt ℝ 2 f x) (hV : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (I • V y)) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  exact hd.clm_apply ((rot E).differentiableAt.comp x hV)

theorem bracket_dc (hf : ContDiffAt ℝ 2 f x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    ddc f x (U x) (V x) =
      (-(4 * Real.pi)⁻¹:ℝ) •
        (fderiv ℝ (fun y ↦ fderiv ℝ f y (I • V y)) x (U x)
         - fderiv ℝ (fun y ↦ fderiv ℝ f y (I • U y)) x (V x)
         - fderiv ℝ f x (I • lieBracket ℝ U V x)) := by
  rw [ddc,bracket_one (diff_dc hf) hU hV]
  simp only [dcLinear_apply,smul_sub,fderiv_fun_const_smul (diff_rotated hf hV),
    fderiv_fun_const_smul (diff_rotated hf hU),smul_apply]

end ANNS.ChapterIII.Cartesian
