module

public import ANNSUedaBridge.HermanScaleExponential

/-! # ANNS III.3.11. The closed annulus for the new angular coordinate. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
structure InAnnulus (r : ℝ) (z : ℂ) : Prop where
  ne : z ≠ 0
  norm : ‖z‖ ≤ bandRadius r
  inv : ‖z⁻¹‖ ≤ bandRadius r

theorem turn_nonzero (z : ℂ) : CircleKAM.turn z ≠ 0 := by
  rw [turn_formula];exact Complex.exp_ne_zero _

theorem turn_modulus (z : ℂ) : ‖CircleKAM.turn z‖ = Real.exp (-2*Real.pi*z.im) := by
  rw [turn_formula,Complex.norm_exp]
  congr 1
  simp

theorem turn_annulus (i : z ∈ band (r+3)) :
    InAnnulus r (CircleKAM.turn z) := by
  obtain ⟨a,b⟩ := abs_le.mp (show |z.im| ≤ r+3 from i)
  refine ⟨turn_nonzero _,?_,?_⟩
  · rw [turn_modulus,bandRadius,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left a Real.pi_pos.le]
  rw [norm_inv,turn_modulus,← Real.exp_neg,bandRadius,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left b Real.pi_pos.le]
end Herman
end
end ANNS.ChapterIII.Dynamics
