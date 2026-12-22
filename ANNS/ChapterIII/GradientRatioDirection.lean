module

public import ANNS.ChapterIII.GradientRatioSpace

/-! # ANNS III.2.57. Bounded directions in affine ratio coordinates. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Set Function Filter Topology Metric
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ComplexTangent
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : E → ℂ} {p : E} {C : ℝ} {g : V → E} {b : V} {Z : Set E}
open Oka.Second
variable {T : E → ℂ} {W : Set E}
variable {w : Total E} {x : E}

def size (F : E → ℂ) (x : E) := ‖F x‖ + ‖fderiv ℂ F x‖

/-- No continuous choice on the zero set is needed. -/
def direction (F : E → ℂ) (x : E) : Pair E :=
  if F x = 0 then 0 else ((size F x : ℂ)⁻¹ • F x,(size F x : ℂ)⁻¹ • fderiv ℂ F x)

def lifted (F : E → ℂ) (x : E) : Total E := (x,direction F x)

theorem size_pos (hf : F x ≠ 0) : 0 < size F x :=
  add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hf) (norm_nonneg _)

theorem scale_norm (hf : F x ≠ 0) : ‖(size F x : ℂ)⁻¹‖ = (size F x)⁻¹ := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (size_pos hf)]

theorem direction_ball (F : E → ℂ) (x : E) : direction F x ∈ closedBall (0 : Pair E) 1 := by
  rw [mem_closedBall_zero_iff,direction]
  split_ifs with h
  · simp
  rw [Prod.norm_def,max_le_iff]
  simp only [norm_smul,scale_norm h,inv_mul_le_iff₀ (size_pos h),mul_one]
  exact ⟨le_add_of_nonneg_right (norm_nonneg _),le_add_of_nonneg_left (norm_nonneg _)⟩

theorem lifted_mem (hf : F x ≠ 0) : lifted F x ∈ ratio F := by
  refine subset_closure ⟨?_,hf⟩
  change (direction F x).1 • fderiv ℂ F x - F x • (direction F x).2 = 0
  rw [direction,ite_eq_right hf]
  simp only [smul_eq_mul,smul_smul, mul_comm,sub_self]

theorem scale_identity (hf : F x ≠ 0) : ‖F x‖ = size F x * ‖scalar (lifted F x)‖ := by
  change ‖F x‖ = size F x * ‖(direction F x).1‖
  rw [direction,ite_eq_right hf]
  simp only [norm_smul,scale_norm hf,mul_inv_cancel_left₀ (size_pos hf).ne']

theorem recover (hf : F x ≠ 0) (h : ‖scalar (lifted F x)‖ ≤ 1/2) :
    ‖F x‖ ≤ 2 * ‖fderiv ℂ F x‖ * ‖scalar (lifted F x)‖ := by
  have hs := scale_identity hf
  have ht : size F x ≤ 2 * ‖fderiv ℂ F x‖ := by
    have he := hs.le.trans (mul_le_mul_of_nonneg_left h (size_pos hf).le)
    unfold size at *
    linarith
  exact hs.le.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

end ANNS.ChapterIII.GradientGraph

