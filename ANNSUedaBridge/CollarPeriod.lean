module

public import ANNSUedaBridge.CollarSlide

/-! # ANNS III.3.12. Compatibility of the two edges of a fundamental strip. -/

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


theorem Allowed.shift (hA : 1 ≤ A) (hx : |z.re| < 1/32) (hy : 3 < |z.im|) :
    Allowed A z ∧ Allowed A (z+A) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  simp only [Allowed,add_im,ofReal_im,add_zero,add_re,ofReal_re,hy,true_or,and_true]
  constructor <;> constructor <;> linarith

theorem Collar.slide_shift (d : Collar A F J) (hp : Periodic F 1) (hx : |z.re| < 1/32)
    (hy : 3 < |z.im|) : slide A F J (z+A) = slide A F J z + A := by
  obtain ⟨a,b⟩ := Allowed.shift d.long hx hy
  have h : second A F J (slide A F J z) = second A F J z - 1 := by
    rw [slide,ite_eq_left hy]
    exact (d.high_step a hy).1.step.1
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((abs_re_le_norm _).trans (d.slide_near a))
  simp only [sub_re,one_re] at h₁ h₂
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  rw [d.second_left (by linarith : (slide A F J z).re < 1/16),
    d.second_left (by linarith : z.re < 1/16)] at h
  apply d.slide_eq hp b
  · rw [add_re,ofReal_re]
    linarith [d.long]
  linear_combination h

end Renormalization
end
end ANNS.ChapterIII.Dynamics
