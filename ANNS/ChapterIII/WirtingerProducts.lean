module

public import ANNS.ChapterIII.WirtingerDerivative

/-! # ANNS III.1.9. Differentiating smooth coefficients in moving holomorphic frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Wirtinger

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x : E}

theorem D_congr (h : f =ᶠ[𝓝 x] g) (v : E) : D f x v = D g x v := by rw [D,D,h.fderiv_eq]

theorem D_sum {ι : Type*} [Fintype ι] {a : ι → E → ℂ} (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (u : E) : D (fun y ↦ ∑ i, a i y) x u = ∑ i, D (a i) x u := by
  simp only [D,fderiv_fun_sum (fun i _ ↦ ha i),sum_apply,
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,Finset.sum_div]

theorem D_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    D (fun y ↦ f y * g y) x u = D f x u * g x + f x * D g x u := by
  simp only [D,fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]
  ring

theorem smooth_conj (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ conj (g y)) x :=
  Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x hg

theorem D_term {a : E → ℂ} (ha : DifferentiableAt ℝ a x)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (u : E) :
    D (fun y ↦ a y * f y * conj (g y)) x u =
      D a x u * f x * conj (g x) + a x * fderiv ℂ f x u * conj (g x) := by
  rw [D_mul (f := fun y ↦ a y * f y) (ha.mul (hf.restrictScalars ℝ)) (smooth_conj (hg.restrictScalars ℝ)),
    D_mul ha (hf.restrictScalars ℝ),D_conj (hg.restrictScalars ℝ),D_holomorphic hf,Db_holomorphic hg,
    map_zero,mul_zero,add_zero,add_mul]

theorem D_zero_of_jet (h : HasFDerivAt f (0 : E →L[ℝ] ℂ) x) (u : E) : D f x u = 0 := by
  simp [D,h.fderiv]

theorem jet_of_D_zero (hf : DifferentiableAt ℝ f x)
    (hz : ∀ u, D f x u = 0) (hb : ∀ u, Db f x u = 0) :
    HasFDerivAt f (0 : E →L[ℝ] ℂ) x := by
  have he : fderiv ℝ f x = 0 := by
    ext v
    rw [real_deriv,hz,hb,add_zero,zero_apply]
  exact he ▸ hf.hasFDerivAt

end ANNS.ChapterIII.Wirtinger
