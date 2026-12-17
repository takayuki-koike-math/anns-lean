module

public import ANNS.ChapterIII.QuadraticModel
public import ANNS.ChapterIII.VanishingJet

/-! # ANNS III.1.14. The second jet of the diagonal quadratic model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {m : ℕ} {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))} {r : Fin m → ℝ}

open Jet

def modelBilin (r : Fin m → ℝ) : Base m →L[ℝ] Base m →L[ℝ] ℝ :=
  ∑ j : Fin m, r j •
    let P : Base m →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (H m) ℝ)
    (innerSL ℝ).bilinearComp P P

theorem model_eq (r : Fin m → ℝ) (u : Base m) : model r u = modelBilin r u u := by
  simp only [modelBilin,sum_apply,smul_apply,ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply,real_inner_self_eq_norm_sq,smul_eq_mul]
  rfl

theorem model_smooth (r : Fin m → ℝ) {k : ℕ∞ω} : ContDiff ℝ k (model r) := by
  rw [show model r = _ from funext (model_eq r)]
  exact (modelBilin r).contDiff.clm_apply contDiff_id

theorem model_fderiv (r : Fin m → ℝ) (u v : Base m) :
    fderiv ℝ (model r) u v = modelBilin r u v + modelBilin r v u := by
  rw [show model r = _ from funext (model_eq r),
    ((modelBilin r).hasFDerivAt.clm_apply (show HasFDerivAt (fun y ↦ y) (ContinuousLinearMap.id ℝ (Base m)) u from hasFDerivAt_id u)).fderiv]
  rfl

theorem model_jet (r : Fin m → ℝ) :
    model r 0 = 0 ∧ fderiv ℝ (model r) 0 = 0 ∧
      ∀ u, sndD (model r) 0 u u = 2 * model r u := by
  refine ⟨by simp [model_eq],ContinuousLinearMap.ext fun u ↦ by simp [model_fderiv],?_⟩
  intro u
  rw [← eval_fderiv (model_smooth r).contDiffAt,funext (fun y ↦ model_fderiv r y u)]
  have he : (fun y ↦ modelBilin r y u + modelBilin r u y) =
    ⇑((modelBilin r).flip u + modelBilin r u) := rfl
  rw [he,ContinuousLinearMap.fderiv,model_eq,two_mul]
  rfl

theorem remainder_jet {K : Base m → ℝ} (hk : ContDiffAt ℝ 2 K 0)
    (h₀ : K 0 = 0) (h₁ : fderiv ℝ K 0 = 0) (h₂ : ∀ u, sndD K 0 u u = 2 * model r u) :
    (K - model r) 0 = 0 ∧ fderiv ℝ (K - model r) 0 = 0 ∧
      ∀ u, sndD (K - model r) 0 u u = 0 := by
  obtain ⟨he,hf,hg⟩ := model_jet r
  have hs : ContDiffAt ℝ 2 (model r) 0 := (model_smooth r).contDiffAt
  refine ⟨by simp [h₀,he],?_,?_⟩
  · rw [fderiv_sub (hk.differentiableAt (by norm_num))
        (hs.differentiableAt (by norm_num)),h₁,hf,sub_zero]
  · intro u
    exact (sndD_sub hk hs u u).trans (by rw [h₂,hg,sub_self])

end ANNS.ChapterIII.Hypersurface
