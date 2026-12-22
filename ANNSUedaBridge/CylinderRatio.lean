module

public import ANNSUedaBridge.CylinderCoefficients

/-! # ANNS III.3.12. The differential ratio on the upper collar and its complement. -/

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
open scoped ContDiff
open Complex


theorem Seams.left (d : Seams A M F) (hl : -1/12 < z.re) (hr : z.re - A ≤ -1/2) :
    numerator A F z = 0 :=
  piece_left d.top d.long hl hr slopeCut_off

theorem Seams.bottom (d : Seams A M F) (hl : -1/12 < z.re) (hr : z.re - A < 1/12)
    (hy : z.im ≤ 0) : numerator A F z = 0 := by
  rcases le_or_gt (z.re-A) (-1/2) with h | h
  · exact d.left hl h
  rw [numerator,piece_right d.top d.long h hr,masked_low _ hy,mul_zero]

def valBar (A : ℝ) (F : ℂ → ℂ) (z : ℂ) := slopeCut (z.re-A)*F (z-A)
def valDz (A : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  1 + valBar A F z + rise (z.re-A) * deriv F (z-A)

theorem piece_high (p : Patch M (localized f F)) (hA : 1 ≤ A)
    (hl : -1/2 < z.re - A) (hr : z.re - A < 1/12) (hy : 1 ≤ z.im) :
    piece A f F z = f (z.re-A) * F (z-A) := by
  rw [piece_right p hA hl hr,masked_high _ hy]
  congr 2
  apply Complex.ext <;> simp

theorem Seams.ratio (d : Seams A M F) (hl : -1/12 < z.re) (hr : z.re - A < 1/12)
    (hy : 1 ≤ z.im) :
    valDz A F z * numerator A F z = valBar A F z * (1 + denominator A F z) := by
  rcases le_or_gt (z.re-A) (-1/2) with h | h
  · rw [d.left hl h,mul_zero,valBar,
      (cuts_off (show 2/5 < |z.re-A| by exact lt_abs.mpr (Or.inr (by linarith)))).1,
      zero_mul,zero_mul]
  rw [denominator,Pi.add_apply,numerator,piece_high d.top d.long h hr hy,
    piece_high d.bot d.long h hr hy,valDz,valBar]
  rcases valueCut_agrees (z.re-A) with he | he
  · simp only [he,zero_mul,mul_zero]
  rw [he]
  ring

end Renormalization
end
end ANNS.ChapterIII.Dynamics
