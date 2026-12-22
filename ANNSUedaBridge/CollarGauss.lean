module

public import ANNSUedaBridge.CollarLogLoss

/-! # ANNS III.3.12. The inverse-renormalization estimate for the Gauss transformation. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}
variable {Y : ℝ} {Q : ℂ → ℂ}


theorem rot_fract (x : ℝ) : rot (Int.fract x : ℝ) = rot x := by
  rw [← spiral_real,← spiral_real]
  apply spiral_eq.mpr
  refine ⟨-⌊x⌋,?_⟩
  rw [Int.fract,ofReal_sub,ofReal_intCast,Int.cast_neg]
  ring

theorem Good.neg (d : Good (rot θ) r) : Good (rot (-θ : ℝ)) r := by
  rw [rot_neg]
  exact d.reflect

/-- A single constant works for all normalized maps and all angles, even
when the integer part of the reciprocal is arbitrarily large. -/
theorem gauss_estimate : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x r : ℝ, 0 < x → x < 1 → Good (rot x) r →
    ∃ s : ℝ, Good (rot (Int.fract (x⁻¹:ℝ) : ℝ)) s ∧
      Real.log x⁻¹ ≤ -Real.log r + x * Real.log s + C := by
  obtain ⟨η,p,m⟩ := universal_lift
  refine ⟨totalLoss η,loss_nonneg p,fun x r hx h₁ d => ?_⟩
  have hA : 1 < x⁻¹ := one_lt_inv₀ hx |>.mpr h₁
  have g : Good (rot (-1 / x⁻¹ : ℝ)) r := by
    rw [div_inv_eq_mul,neg_one_mul]
    exact d.neg
  rw [rot_fract]
  refine ⟨_,renormalize p m hA g,?_⟩
  simpa only [div_inv_eq_mul,mul_comm x] using radius_estimate p hA.le d.pos

end Renormalization
end
end ANNS.ChapterIII.Dynamics
