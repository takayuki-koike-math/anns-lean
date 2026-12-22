module

public import ANNS.ChapterIII.UedaOscillation

/-! # ANNS III.2.204. The oscillation and modulus estimates on complex balls of arbitrary dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate

open Set Metric
set_option backward.defeqAttrib.useBackward true

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : ℝ}
variable {c x y : E} {f : E → ℂ}

theorem slice_mem (hx : x ∈ ball c (R / 16)) (hy : y ∈ ball c (R / 16))
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
    (t * 5) • (x - y) + y ∈ ball c R := by
  have hd := dist_triangle_right x y c
  rw [mem_ball] at hx hy ⊢
  have hn : ‖t * 5‖ ≤ 5 := by
    rw [norm_mul,Complex.norm_ofNat]
    nlinarith [mem_ball_zero_iff.mp ht]
  apply (dist_triangle _ y _).trans_lt
  rw [dist_eq_norm,add_sub_cancel_right,norm_smul,← dist_eq_norm]
  have hR : 0 < R := by linarith [dist_nonneg (x := x) (y := c)]
  linarith [mul_le_mul_of_nonneg_right hn (dist_nonneg (x := x) (y := y))]

theorem ball_oscillation (hf : DifferentiableOn ℂ f (ball c R))
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ 1)
    (hx : x ∈ ball c (R / 16)) (hy : y ∈ ball c (R / 16)) :
    ‖f x - f y‖ ≤ 4 * (1 - ‖f y‖) := by
  let p (t : ℂ) := (t * 5) • (x - y) + y
  have hm : MapsTo p (ball (0 : ℂ) 1) (ball c R) := fun _ ht => slice_mem hx hy ht
  have h : Differentiable ℂ p :=
    ((differentiable_id.mul_const 5).smul_const (x - y)).add_const y
  have e : p (5 : ℂ)⁻¹ = x := by simp [p]
  have d : p 0 = y := by simp [p]
  have h₁ : ‖(5 : ℂ)⁻¹‖ < (1 : ℝ) / 4 := by rw [norm_inv,Complex.norm_ofNat]; norm_num
  have ht := unitDisc_oscillation_quarter (hf.comp h.differentiableOn hm)
    (fun z hz => hb _ (hm hz)) h₁ (w := 0) (by norm_num)
  simpa only [Function.comp_apply,e,d] using ht

theorem ball_deficit (hf : DifferentiableOn ℂ f (ball c R))
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ 1)
    (hx : x ∈ ball c (R / 16)) (hy : y ∈ ball c (R / 16)) :
    1 - ‖f x‖ ≤ 5 * (1 - ‖f y‖) := by
  have h := norm_sub_norm_le (f y) (f x)
  rw [norm_sub_rev] at h
  linarith [ball_oscillation hf hb hx hy]

end ANNS.ChapterIII.UedaEstimate
