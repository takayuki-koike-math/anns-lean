module

public import ANNS.ChapterIII.PluriharmonicAt

/-! # ANNS III.2.75. Additivity and complex scalar multiplication of the complex Hessian. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x : E} {U : Set E} {n m : ℕ}

theorem add_D (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    D (f + g) x v = D f x v + D g x v := by
  simp only [D,fderiv_add hf hg,add_apply]
  ring

theorem add_Db (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    Db (f + g) x v = Db f x v + Db g x v := by
  simp only [Db,fderiv_add hf hg,add_apply]
  ring

theorem scale_D (a : ℂ) (hf : DifferentiableAt ℝ f x) (v : E) :
    D (a • f) x v = a * D f x v := by
  simp only [D,fderiv_const_smul hf,smul_apply,smul_eq_mul]
  ring

theorem scale_Db (a : ℂ) (hf : DifferentiableAt ℝ f x) (v : E) :
    Db (a • f) x v = a * Db f x v := by
  simp only [Db,fderiv_const_smul hf,smul_apply,smul_eq_mul]
  ring

theorem add_levi (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    levi (f+g) x u v = levi f x u v + levi g x u v := by
  have hh : (fun z ↦ Db (f+g) z v) =ᶠ[𝓝 x]
      (fun z ↦ Db f z v) + (fun z ↦ Db g z v) := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with z ha hb
    exact add_Db (ha.differentiableAt (by norm_num)) (hb.differentiableAt (by norm_num)) v
  exact (D_congr hh u).trans (add_D ((smooth_Db hf v).differentiableAt (by simp))
    ((smooth_Db hg v).differentiableAt (by simp)) u)

theorem scale_levi (a : ℂ) (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    levi (a • f) x u v = a * levi f x u v := by
  have hh : (fun z ↦ Db (a • f) z v) =ᶠ[𝓝 x] a • (fun z ↦ Db f z v) := by
    filter_upwards [hf.eventually (by simp)] with z ha
    exact scale_Db a (ha.differentiableAt (by norm_num)) v
  exact (D_congr hh u).trans (scale_D a ((smooth_Db hf v).differentiableAt (by simp)) u)

theorem At.add (hf : At f x) (hg : At g x) : At (f+g) x := by
  refine ⟨hf.1.add hg.1,fun u v ↦ ?_⟩
  rw [add_levi hf.1 hg.1,hf.2,hg.2,add_zero]

theorem At.smul (a : ℂ) (hf : At f x) : At (a • f) x := by
  refine ⟨contDiffAt_const.smul hf.1,fun u v ↦ ?_⟩
  rw [scale_levi a hf.1,hf.2,mul_zero]

theorem At.neg (hf : At f x) : At (-f) x := by
  simpa only [neg_one_smul] using hf.smul (-1)

theorem At.sub (hf : At f x) (hg : At g x) : At (f-g) x := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end ANNS.ChapterIII.Pluriharmonic
