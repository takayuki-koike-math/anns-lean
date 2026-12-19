module

public import ANNS.ChapterIII.SliceTransform

/-! # ANNS III.2.114. Linearity, locality along lines, and the scalar kernel identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

theorem solveOne_integral (i : Fin n) (f : H n → ℂ) (z : H n) :
    solveOne i f z = (Real.pi:ℂ)⁻¹ * -(∫ w : ℂ,w⁻¹ * f (z + w • e i)) := by
  simp only [solveOne,transform_eq,sub_zero,line]

theorem solveOne_congr (i : Fin n) (he : ∀ w : ℂ,f (z+w • e i) = g (z+w • e i)) :
    solveOne i f z = solveOne i g z := by
  rw [solveOne,solveOne,show line i f z = line i g z from funext he]

theorem line_integrable (i : Fin n) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (z : H n) :
    Integrable (fun w : ℂ ↦ w⁻¹ * f (z+w • e i)) := by
  simpa only [sub_zero,line] using
    kernel_test 0 (line_smooth i hf z).continuous (line_compact i hk z)

theorem solveOne_add (i : Fin n) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g) (z : H n) :
    solveOne i (f+g) z = solveOne i f z + solveOne i g z := by
  simp only [solveOne_integral,Pi.add_apply,mul_add,integral_add
    (line_integrable i hf hk z) (line_integrable i hg hl z),neg_add]

theorem solveOne_smul (i : Fin n) (c : ℂ) (f : H n → ℂ) (z : H n) :
    solveOne i (c • f) z = c * solveOne i f z := by
  simp only [solveOne_integral,Pi.smul_apply,smul_eq_mul,
    mul_left_comm (_⁻¹ : ℂ) c,integral_const_mul]
  ring

theorem solveOne_zero (i : Fin n) (he : ∀ w : ℂ,f (z+w • e i) = 0) :
    solveOne i f z = 0 := by
  simp only [solveOne_integral,he,mul_zero,integral_zero,neg_zero]

end ANNS.ChapterIII.LocalDolbeault
