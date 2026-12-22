module

public import ANNSUedaBridge.HermanRowsSlice

/-! # ANNS III.3.11. Vertical attenuation with no change on the required patch. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
def attenuate (y : ℝ) := Real.exp (min 0 (1-|y|))

def cropHeight (H y : ℝ) := min (H-10) (max (10-H) (H*y))

theorem attenuate_cont : Continuous attenuate := by
  unfold attenuate
  fun_prop

theorem attenuate_exact (p : |y| ≤ 1) : attenuate y = 1 := by
  rw [attenuate,min_eq_left (by linarith),Real.exp_zero]

theorem attenuate_bound (y : ℝ) : ‖(attenuate y:ℂ)‖ ≤ Real.exp 1 * envelope y := by
  rw [norm_real,Real.norm_eq_abs,attenuate,abs_of_pos (Real.exp_pos _),envelope,← Real.exp_add,
    Real.exp_le_exp,← sub_eq_add_neg]
  exact min_le_right _ _

theorem crop_cont (H : ℝ) : Continuous (cropHeight H) := by
  unfold cropHeight
  fun_prop

theorem crop_bound (s : 10 ≤ H) (y : ℝ) : |cropHeight H y| ≤ H-10 := by
  rw [cropHeight,abs_le]
  exact ⟨le_min (by linarith) (le_max_of_le_left (by linarith)),min_le_left _ _⟩

theorem crop_exact (s : 0 < H) (p : |y| ≤ H-10) :
    cropHeight H (y/H) = y ∧ attenuate (y/H) = 1 := by
  rw [cropHeight,mul_div_cancel₀ _ s.ne',max_eq_right (by linarith [abs_le.mp p]),
    min_eq_right (abs_le.mp p).2]
  exact ⟨rfl,attenuate_exact (by rw [abs_div,abs_of_pos s,div_le_iff₀ s];linarith)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
