module

public import ANNSUedaBridge.CollarTranslation
public import ANNSUeda.Suspension.Cylinder
public import ANNSUedaBridge.QuadraticTerms

/-! # ANNS III.3.12. Exponential coordinates with the upper end at zero. -/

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


/-- The positive sign agrees with the multiplier convention for (251). -/
def spiral (z : ℂ) := cyl (-z)

theorem spiral_exp (z : ℂ) : spiral z = exp (-scale*z) := by
  simp [spiral,cyl]

theorem spiral_real (x : ℝ) : spiral x = rot x := by
  rw [spiral_exp,rot_real,scale]
  push_cast
  congr 1
  ring

theorem spiral_ne (z : ℂ) : spiral z ≠ 0 := cyl_nonzero _

theorem spiral_norm (z : ℂ) : ‖spiral z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [spiral,cyl_norm,neg_im,mul_neg]

theorem spiral_add (v z : ℂ) : spiral (v+z) = spiral v * spiral z := by
  rw [spiral,neg_add,cyl_add]; rfl

theorem spiral_sub (v z : ℂ) : spiral (v-z) = spiral v / spiral z := by
  rw [spiral_exp,spiral_exp,spiral_exp,mul_sub,exp_sub]

@[simp] theorem spiral_zero : spiral 0 = 1 := by simp [spiral_exp]

theorem spiral_eq : spiral z = spiral w ↔ ∃ m : ℤ, z = (m:ℂ)+w := by
  rw [spiral,spiral,cyl_eq]
  constructor <;> rintro ⟨m,h⟩ <;> refine ⟨-m,?_⟩ <;> rw [Int.cast_neg]
  · linear_combination -h
  · linear_combination -h

theorem spiral_period : Periodic spiral 1 :=
  fun z => spiral_eq.mpr ⟨1,by rw [Int.cast_one,add_comm]⟩

theorem spiral_deriv (z : ℂ) : HasDerivAt spiral (spiral z * -scale) z := by
  have h := (cyl_deriv (-z)).comp z (hasDerivAt_id' z).neg
  simpa only [comp_def,mul_neg,mul_one,spiral] using! h

def deck (A : ℝ) (z : ℂ) := spiral (z / A)

theorem deck_norm (A : ℝ) (z : ℂ) :
    ‖deck A z‖ = Real.exp (-(2 * Real.pi * z.im / A)) := by
  rw [deck,spiral_norm,div_ofReal_im,mul_div_assoc]

theorem deck_ne (A : ℝ) (z : ℂ) : deck A z ≠ 0 := spiral_ne _

theorem deck_add (A : ℝ) (z w : ℂ) : deck A (z+w) = deck A z * deck A w := by
  rw [deck,add_div,spiral_add]; rfl

theorem deck_sub (A : ℝ) (z w : ℂ) : deck A (z-w) = deck A z / deck A w := by
  rw [deck,sub_div,spiral_sub]; rfl

theorem deck_deriv (A : ℝ) (z : ℂ) :
    HasDerivAt (deck A) (deck A z * -scale * (1/(A:ℂ))) z :=
  (spiral_deriv _).comp z ((hasDerivAt_id' z).div_const _)

theorem deck_strict (hA : 0 < A) (z : ℂ) :
    ∃ q : ℂ, q ≠ 0 ∧ HasStrictDerivAt (deck A) q z := by
  have h : Differentiable ℂ (deck A) := fun w => (deck_deriv A w).differentiableAt
  refine ⟨_,?_,((h.analyticAt z).hasStrictDerivAt)⟩
  rw [(deck_deriv _ _).deriv]
  exact mul_ne_zero (mul_ne_zero (deck_ne _ _) (neg_ne_zero.mpr scale_ne))
    (one_div_ne_zero (ofReal_ne_zero.mpr hA.ne'))

end Renormalization
end
end ANNS.ChapterIII.Dynamics
