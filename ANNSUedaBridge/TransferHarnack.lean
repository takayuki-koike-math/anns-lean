module

public import ANNSUedaBridge.TransferLogarithm

/-! # ANNS III.3.12. Harnack's estimate on the half disk. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Transfer
variable {X : Type*} [TopologicalSpace X] {U : Set X}
variable {r R δ : ℝ} {a b c z w : ℂ} {g : ℂ → ℂ} {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}


/-- The Cayley transform, in translated coordinates. -/
theorem cayley_bound {s : ℝ} (hs : 0 < s) (hz : 0 < z.re + s) :
    ‖z‖ < ‖z + (2*s : ℝ)‖ := by
  have t := mul_pos hs hz
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  nlinarith only [t]

theorem harnack_re (hg : DifferentiableOn ℂ g (ball 0 r))
    (hpos : ∀ t ∈ ball 0 r, 0 < (g t).re) (hr : 0 < r) (ha : ‖a‖ ≤ r/2) :
    (g a).re ≤ 3 * (g 0).re := by
  let u := fun t => g t - g 0
  let s := (g 0).re
  have hs : 0 < s := hpos 0 (mem_ball_self hr)
  have hb : ∀ t ∈ ball 0 r, ‖u t‖ < ‖u t + (2*s : ℝ)‖ := by
    intro t ht
    apply cayley_bound hs
    simpa [u,s] using hpos _ ht
  have hn (t) (ht : t ∈ ball (0 : ℂ) r) := (norm_nonneg _).trans_lt (hb t ht)
  let v := fun t => u t / (u t + (2*s : ℝ))
  have hv : DifferentiableOn ℂ v (ball 0 r) :=
    (hg.sub_const _).div ((hg.sub_const _).add_const _) (fun t ht => norm_pos_iff.mp (hn t ht))
  have hz : v 0 = 0 := by simp [v,u]
  have hm : MapsTo v (ball 0 r) (closedBall (v 0) 1) := by
    intro t ht
    rw [hz,mem_closedBall_zero_iff]
    exact (norm_div _ _).trans_le ((div_le_one (hn t ht)).mpr (hb t ht).le)
  have h : a ∈ ball 0 r := mem_ball_zero_iff.mpr (ha.trans_lt (half_lt_self hr))
  have h₁ := Complex.dist_le_div_mul_dist_of_mapsTo_ball hv hm h
  rw [hz,dist_zero_right,dist_zero_right] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [show 1 / r * (r / 2) = 1 / 2 by field_simp,show v a = u a / (u a + (2*s : ℝ)) from rfl,norm_div,
    div_le_iff₀ (hn a h)] at h₂
  have h₃ := norm_add_le (u a) ((2*s : ℝ) : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at h₃
  have h₄ := Complex.re_le_norm (u a)
  rw [show (u a).re = (g a).re - s from Complex.sub_re _ _] at h₄
  change _ ≤ 3 * s
  linarith only [h₂,h₃,h₄]

end Transfer
end
end ANNS.ChapterIII.Dynamics
