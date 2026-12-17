module

public import ANNS.ChapterI.FlowRegularity
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # ANNS III.1, p.368. Interchanging the time derivative and initial-value derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 493000

namespace ANNS.ChapterIII.Flow

open Function Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {t : ℝ} {φ : ℝ → E → E}

theorem slice_right (h : DifferentiableAt ℝ (uncurry φ) (t,x)) (w : E) :
    fderiv ℝ (φ t) x w = fderiv ℝ (uncurry φ) (t,x) (0,w) := by
  have d := h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  exact DFunLike.congr_fun d.fderiv w

theorem slice_left (h : DifferentiableAt ℝ (uncurry φ) (t,x)) :
    deriv (fun s ↦ φ s x) t = fderiv ℝ (uncurry φ) (t,x) (1,0) :=
  by
    have hd := h.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    exact hd.deriv

theorem mixed_deriv (h : ContDiffAt ℝ 2 (uncurry φ) (t,x))
    (hd : ∀ᶠ p in 𝓝 (t,x), DifferentiableAt ℝ (uncurry φ) p) (w : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (φ s) x w)
      (fderiv ℝ (fun y ↦ deriv (fun s ↦ φ s y) t) x w) t := by
  let F := fderiv ℝ (uncurry φ)
  have hF : DifferentiableAt ℝ F (t,x) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : (fun s ↦ fderiv ℝ (φ s) x w) =ᶠ[𝓝 t] (fun s ↦ F (s,x) (0,w)) :=
    ((continuousAt_id.prodMk_nhds continuousAt_const).eventually hd).mono
      fun s hs ↦ slice_right hs w
  have hk : (fun y ↦ deriv (fun s ↦ φ s y) t) =ᶠ[𝓝 x] (fun y ↦ F (t,y) (1,0)) :=
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually hd).mono
      fun y hy ↦ slice_left hy
  have hL := (ContinuousLinearMap.apply ℝ E ((1:ℝ),(0:E))).hasFDerivAt.comp x
    (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x))
  have hR := (ContinuousLinearMap.apply ℝ E ((0:ℝ),w)).hasFDerivAt.comp_hasDerivAt t
    (hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
  rw [hk.fderiv_eq]
  have h₁ : fderiv ℝ (fun y ↦ F (t,y) (1,0)) x w = fderiv ℝ F (t,x) (0,w) (1,0) :=
    DFunLike.congr_fun hL.fderiv w
  rw [h₁,h.isSymmSndFDerivAt (by simp) (0,w) (1,0)]
  exact hR.congr_of_eventuallyEq he

end ANNS.ChapterIII.Flow
