module

public import ANNSUedaBridge.CylinderMajorant

/-! # ANNS III.3.12. Combining two bounds for a short supported Fourier coefficient. -/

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


theorem frequency_lower (hA : 0 < A) (n : ℤ) : |(n:ℝ)| ≤ |freq A n| * A := by
  rw [freq,abs_div,abs_of_pos hA,div_mul_cancel₀ _ hA.ne',abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

theorem mass_denominator (hA : 1 ≤ A) (n : ℤ) :
    (A + |(n:ℝ)|) * (A + |(n:ℝ)| + 1) ≤ 4 * (A^2 + |(n:ℝ)|^2) := by
  have h : 1 ≤ A + |(n:ℝ)| := hA.trans (le_add_of_nonneg_right (abs_nonneg _))
  calc
    _ ≤ (A + |(n:ℝ)|) * (2*(A + |(n:ℝ)|)) := by gcongr; linarith
    _ ≤ _ := by nlinarith only [sq_nonneg (A - |(n:ℝ)|)]

theorem mass_bound (hA : 1 ≤ A) (h : 0 ≤ x) (h₁ : x ≤ M)
    (h₂ : |freq A n|^2 * x ≤ M) :
    x/A ≤ 8*M*mass A n := by
  have hp : 0 < A := zero_lt_one.trans_le hA
  have t : |(n:ℝ)|^2*x ≤ M*A^2 := calc
    _ ≤ (|freq A n| * A)^2 * x := by gcongr; exact frequency_lower hp _
    _ = |freq A n|^2 * x * A^2 := by ring
    _ ≤ _ := by gcongr
  rw [mass,← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
  calc
    _ ≤ x * (4 * (A^2 + |(n:ℝ)|^2)) :=
      mul_le_mul_of_nonneg_left (mass_denominator hA n) h
    _ ≤ _ := by linarith only [t,mul_le_mul_of_nonneg_right h₁ (sq_nonneg A)]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
