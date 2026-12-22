module

public import ANNS.ChapterIII.TangentIndexLift

/-! # ANNS v1.2 p.517, III.2.178. An explicit real lift on a small coordinate circle -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 720000

open Set Filter unitInterval ANNS.AlgebraicTopology
open scoped Topology Classical Real ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.TangentIndex


variable {F : ℂ → ℂ} {a : ℂ} {r : ℝ}

/-- An inverse m-fold turn times a phase with a real argument has index −m.
The initial angle cancels in the based loop. -/
theorem of_angle (m : ℕ) (u : Circle) (p : I → ℝ)
    (hc : Continuous p) (hp : p 1 = p 0)
    (hne : ∀ t, F (around a r t) ≠ 0)
    (h : ∀ t, direction (F (around a r t)) =
      (circleCover t)⁻¹ ^ m * (Circle.exp (p t) * u)) :
    OnCircle F a r (-(m:ℤ)) := by
  let l : C(I, ℝ) := ⟨fun t ↦ -((m:ℝ)*t) + (p t - p 0) / (2 * π),
    (continuous_const.mul continuous_subtypeVal).neg.add
      ((hc.sub continuous_const).div_const _)⟩
  have h0 : l 0 = 0 := by simp [l]
  have h1 : l 1 = Int.cast (R:=ℝ) (-(m:ℤ)) := by simp [l,hp]
  refine of_lift hne l h0 h1 ?_
  intro t
  rw [h,h,show ((0:I):ℝ) = 0 from rfl,circleCover_zero,inv_one,one_pow,one_mul,
    mul_div_assoc,mul_div_mul_right_eq_div,← Circle.exp_sub]
  change Circle.exp (2 * π * (-((m:ℝ)*t) + (p t - p 0) / (2 * π))) = _
  have hθ : 2 * π * (-((m:ℝ)*(t:ℝ)) + (p t - p 0) / (2 * π)) =
      m • -(2 * π * (t:ℝ)) + (p t - p 0) := by
    rw [mul_add,mul_div_cancel₀ _ (ne_of_gt Real.two_pi_pos),nsmul_eq_mul]
    ring
  rw [hθ,Circle.exp_add,Circle.exp_nsmul,Circle.exp_neg,circleCover]

theorem argument_factor {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction z = Circle.exp (z / w).arg * direction w := by
  change direction z = direction (z / w) * direction w
  rw [← direction_mul (div_ne_zero hz hw) hw,div_mul_cancel₀ _ hw]

theorem around_eventually {P : ℂ → Prop} (ha : ∀ᶠ z in 𝓝 a, P z) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ t : I, P (around a ρ t) := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp ha
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with ρ hρ hs
  exact fun t ↦ h ((around_dist a hρ t).trans_lt hs)

end ANNS.ChapterIII.ComplexGeometry.TangentIndex
