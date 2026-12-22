module

public import ANNSUedaBridge.CollarOtherFixed

/-! # ANNS III.3.12. The scaled radius is universally bounded. -/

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


theorem multiplier_ne (hA : 1 < A) : rot (-1/A : ℝ) ≠ 1 := by
  intro h
  have t : deck A (-1) = deck A 0 := by simp [deck_minus,h,show deck A 0 = 1 by simp [deck]]
  obtain ⟨m,hm⟩ := (deck_eq (zero_lt_one.trans hA)).mp t
  have e : (-1:ℝ) = m*A := by simpa using congrArg Complex.re hm
  have hv : (m:ℝ) < 0 := neg_of_mul_neg_left (by linarith : (m:ℝ)*A < 0) (by linarith)
  have hu : m < 0 := by exact_mod_cast hv
  have hl : (m:ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
  nlinarith

theorem Good.scaled (d : Good (rot (-1/A : ℝ)) r) (hA : 1 < A) : A*r ≤ 32 := by
  rcases le_or_gt A 8 with ht | ht
  · nlinarith [d.small,d.pos]
  have p := zero_lt_one.trans hA
  have h := d.obstruction (rot_norm _) (multiplier_ne hA)
  have b : ‖(-1:ℂ)/(A:ℂ)‖ = 1/A := by
    rw [norm_div,norm_neg,norm_one,norm_real,Real.norm_eq_abs,abs_of_pos p]
  rw [norm_sub_rev,← deck_minus,deck] at h
  have u := h.trans (spiral_small (by rw [b,div_le_div_iff₀ p (by norm_num)]; linarith))
  rw [b,← mul_div_assoc,le_div_iff₀ p] at u
  linarith

end Renormalization
end
end ANNS.ChapterIII.Dynamics
