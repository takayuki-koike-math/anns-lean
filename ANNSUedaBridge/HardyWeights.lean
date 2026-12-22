module

public import ANNSUedaBridge.HardyEvaluation

/-! # ANNS III.3.13. Uniform square-sum bound on the convolution kernel. -/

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

namespace Schwarzian.Space
open Schroeder

variable {s t n m : ℕ} {a b u v : H} {x z μ : ℂ} {c : ℝ} {f g : ℕ → ℂ}

def kernel (s i j : ℕ) : ℝ :=
  weight s (i+j) / (weight s i * weight s j)

def square (i : ℕ) : ℝ := 1/((i:ℝ)+1)^2

theorem square_nonneg (i : ℕ) : 0 ≤ square i := by unfold square; positivity

theorem square_summable : Summable square := by
  have t := ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)).comp_injective
    (show Function.Injective Nat.succ from Nat.succ_injective)
  unfold square
  simpa [Function.comp_def] using t

theorem kernel_nonneg (s i j : ℕ) : 0 ≤ kernel s i j := by
  unfold kernel weight
  positivity

theorem kernel_le (hs : 0 < s) (i j : ℕ) :
    (kernel s i j)^2 ≤ 2*(square i+square j) := by
  let x : ℝ := (i:ℝ)+1
  let y : ℝ := (j:ℝ)+1
  have hx : 1 ≤ x := by simp [x]
  have hy : 1 ≤ y := by simp [y]
  have xp := zero_lt_one.trans_le hx
  have yp := zero_lt_one.trans_le hy
  have e : kernel s i j = ((x+y-1)/(x*y))^s := by
    rw [div_pow,mul_pow]
    unfold kernel weight x y
    push_cast
    ring_nf
  have h : (x+y-1)/(x*y) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have b : kernel s i j ≤ 1/x+1/y := by
    rw [e]
    refine (pow_le_of_le_one (div_nonneg (by linarith) (by positivity)) h hs.ne').trans ?_
    field_simp
    linarith
  refine (pow_le_pow_left₀ (kernel_nonneg s i j) b 2).trans ?_
  change _ ≤ 2*(1/x^2+1/y^2)
  rw [← one_div_pow,← one_div_pow]
  nlinarith [sq_nonneg (1/x-1/y)]

end Schwarzian.Space
end
end ANNS.ChapterIII.Dynamics
