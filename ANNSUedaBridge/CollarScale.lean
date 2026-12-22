module

public import ANNSUedaBridge.CollarExponentialBounds

/-! # ANNS III.3.12. Two distinguished points and the bound on the displacement factor. -/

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


theorem deck_step (hA : 1 ≤ A) (h : ‖z + 1‖ ≤ 1/5000) :
    ‖deck A z‖ ≤ 5/4 ∧ ‖deck A z - 1‖ ≤ factor/A := by
  have e : ‖deck A 1‖ = 1 := by simp [deck_norm]
  have he := deck_small hA (h.trans (by norm_num))
  constructor
  · have h' := norm_add_le (deck A (z+1)-1) 1
    rw [sub_add_cancel,norm_one,deck_add,norm_mul,e,mul_one] at h'
    rw [deck_add] at he
    linarith
  apply deck_difference hA
  have b := norm_sub_le (z+1) 1
  rw [add_sub_cancel_right,norm_one] at b
  linarith

theorem Collar.slide_factor (d : Collar A F J) (a : Allowed A z) :
    ‖deck A (slide A F J z-z)‖ ≤ 5/4 ∧
    ‖deck A (slide A F J z-z) - 1‖ ≤ factor/A := by
  apply deck_step d.long
  rw [show slide A F J z-z+1 = slide A F J z - (z-1) by abel]
  exact d.slide_near a

def diameter : ℝ := 32*factor

theorem diameter_pos : 0 < diameter := mul_pos (by norm_num) factor_pos
theorem diameter_ge : 32 ≤ diameter := by unfold diameter; linarith [factor_ge]

def node (A : ℝ) : ℂ := (diameter / A : ℝ)

theorem node_norm (hA : 0 < A) : ‖node A‖ = diameter/A := by
  rw [node,norm_real,Real.norm_eq_abs,abs_of_pos (div_pos diameter_pos hA)]

theorem node_ne (hA : 0 < A) : node A ≠ 0 :=
  ofReal_ne_zero.mpr (div_pos diameter_pos hA).ne'

end Renormalization
end
end ANNS.ChapterIII.Dynamics
