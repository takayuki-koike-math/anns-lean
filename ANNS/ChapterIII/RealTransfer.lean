module

public import ANNS.ChapterIII.RealGradient
public import ANNS.ChapterIII.PrincipalResolution
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # ANNS III.2.57. Passing to the real slice and arbitrary real coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

open Complexification

theorem real_slice (res : PrincipalResolution n) {f : R n → ℝ} {a : R n}
    (hf : AnalyticAt ℝ f a) (hz : f a = 0) :
    Estimate (𝓝 a) (fun x ↦ ‖f x‖) (fun x ↦ ‖fderiv ℝ f x‖) := by
  obtain ⟨F,hF,he⟩ := extend hf
  have hz' : F (includeReal n a) = 0 := by rw [he.self_of_nhds,hz,Complex.ofReal_zero]
  refine (holomorphic res hF hz').transfer (a := includeReal n) (includeReal n).continuous.continuousAt
    ?_ zero_lt_two (compare_near hf hF he)
  filter_upwards [he] with x hx
  rw [hx,Complex.norm_real]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {a : E}

theorem coordinates (e : E ≃L[ℝ] R n)
    (hf : AnalyticAt ℝ f a)
    (h : Estimate (𝓝 (e a)) (fun y ↦ ‖f (e.symm y)‖)
      (fun y ↦ ‖fderiv ℝ (f ∘ e.symm) y‖)) :
    Estimate (𝓝 a) (fun x ↦ ‖f x‖) (fun x ↦ ‖fderiv ℝ f x‖) := by
  let L := e.symm.toContinuousLinearMap
  refine h.transfer (a := e) e.continuous.continuousAt
    (Eventually.of_forall fun x ↦ by rw [e.symm_apply_apply]) (L := ‖L‖+1) (by positivity) ?_
  filter_upwards [hf.eventually_analyticAt] with x hx
  have h₁ : DifferentiableAt ℝ f (e.symm (e x)) := by rw [e.symm_apply_apply]; exact hx.differentiableAt
  rw [fderiv_comp (e x) h₁ e.symm.differentiableAt,e.symm_apply_apply,e.symm.fderiv,mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

theorem local_real [FiniteDimensional ℝ E] (res : PrincipalResolution (Module.finrank ℝ E)) (hf : AnalyticAt ℝ f a)
    (hz : f a = 0) : Estimate (𝓝 a) (fun y ↦ ‖f y‖) (fun y ↦ ‖fderiv ℝ f y‖) := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have he : AnalyticAt ℝ (f ∘ e.symm) (e a) := by
    have h : AnalyticAt ℝ f (e.symm (e a)) := by simpa using hf
    exact h.comp (f := e.symm) (e.symm.toContinuousLinearMap.analyticAt _)
  exact coordinates e hf (real_slice res he (by simpa using hz))

theorem shifted [FiniteDimensional ℝ E] (res : PrincipalResolution (Module.finrank ℝ E)) (hf : AnalyticAt ℝ f a) :
    Estimate (𝓝 a) (fun x ↦ |f x - f a|) (fun x ↦ ‖fderiv ℝ f x‖) := by
  let g := fun x ↦ f x - f a
  have hg : AnalyticAt ℝ g a := hf.sub analyticAt_const
  obtain ⟨θ,hθ,C,hc,h⟩ := local_real res hg (sub_self (f a))
  refine ⟨θ,hθ,C,hc,?_⟩
  filter_upwards [hf.eventually_analyticAt,h] with x hx he
  have eq : fderiv ℝ g x = fderiv ℝ f x :=
    (hx.differentiableAt.hasFDerivAt.sub_const (f a)).fderiv
  rwa [eq,Real.norm_eq_abs] at he

end ANNS.ChapterIII.Gradient
