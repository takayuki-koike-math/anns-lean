module

public import ANNSUedaBridge.HermanCycleAngle

/-! # ANNS III.3.11. The limit is univalent on a narrower band and restricts to a real unit. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
open CircleKAM CircleDeg1Lift Complex
variable {V W U : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ} {a b d h ξ ζ : ℂ} {q p : ℕ}
  {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}
variable {Uₙ : ℕ → CircleDeg1Liftˣ} {T : CircleDeg1Lift}

theorem motion_injective (u : Signal (motion F θ) (r+2) 1) : InjOn F (band r) := by
  intro z h w j e
  have t := (band_convex r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (u.analytic z (band_mono (by linarith) hz)).differentiableAt)
    (fun _ a => u.cauchy (show (0:ℝ)<2 by norm_num) (band_mono (by linarith) a)) h j
  unfold motion at t
  rw [e,sub_sub_sub_cancel_left,add_sub_add_right_eq_sub,norm_sub_rev] at t
  apply (sub_eq_zero.mp (norm_eq_zero.mp ?_)).symm
  linarith [norm_nonneg (w-z)]

theorem unit_of_axis (p : 0 ≤ r) (a : AnalyticOnNhd ℂ F (band r)) (u : InjOn F (band r))
    (e : ∀ x : ℝ, F x = (T x:ℂ)) : IsUnit T := by
  apply isUnit_iff_bijective.mpr
  refine ⟨?_,T.continuous_iff_surjective.mp ?_⟩
  · intro x y h
    exact ofReal_injective (u (real_mem p x) (real_mem p y) (by rw [e,e,h]))
  apply continuous_iff_continuousAt.mpr
  intro x
  have j := (a _ (real_mem p x)).re_ofReal.continuousAt
  simp only [e,ofReal_re] at j
  exact j
end Herman
end
end ANNS.ChapterIII.Dynamics
