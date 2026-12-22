module

public import ANNSUedaBridge.AmbientDiskOrder
public import ANNSUedaBridge.LinearGermNormalize

/-! # ANNS III.3.10. Changing the derivative rescales the parameter radius. -/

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
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
  {b c : ℂ} {θ : ℝ}
open ANNS.ChapterIV.Suspension
def scaledRadius (b : ℂ) (R : ℝ≥0∞) := ENNReal.ofReal ‖b‖ * R

theorem scaled_pos (w : b ≠ 0) (u : 0 < R) : 0 < scaledRadius b R :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr w)).ne' u.ne'

theorem mem_scaled (w : b ≠ 0) :
    b*z ∈ eball (0:ℂ) (scaledRadius b R) ↔ z ∈ eball (0:ℂ) R := by
  rw [mem_iff,mem_iff,scaledRadius,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr w)).ne'
    ENNReal.ofReal_ne_top

theorem div_mem (w : b ≠ 0) :
    z/b ∈ eball (0:ℂ) R ↔ z ∈ eball (0:ℂ) (scaledRadius b R) := by
  rw [← mem_scaled w,mul_div_cancel₀ _ w]

theorem image_scaled (w : b ≠ 0) (h : ℂ → ℂ) (R : ℝ≥0∞) :
    region (fun z => h (z/b)) (scaledRadius b R) = region h R := by
  ext y
  constructor
  · rintro ⟨z,t,rfl⟩
    exact ⟨_,(div_mem w).mpr t,rfl⟩
  rintro ⟨z,t,rfl⟩
  exact ⟨_,(mem_scaled w).mpr t,congrArg h (mul_div_cancel_left₀ _ w)⟩
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
