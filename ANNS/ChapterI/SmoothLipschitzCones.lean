module

public import ANNS.ChapterI.SmoothLipschitzLattice
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth cones with a controlled vertex error in a real inner product space
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.SmoothLipschitz
open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d L : ℝ}

def rounded (d : ℝ) (u : E) := √(‖u‖ ^ 2 + d ^ 2)

omit [InnerProductSpace ℝ E] in
theorem rounded_bounds (hd : 0 < d) (u : E) :
    ‖u‖ ≤ rounded d u ∧ rounded d u ≤ ‖u‖ + d := by
  unfold rounded
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · exact (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_nonneg (norm_nonneg u) hd.le]⟩)

omit [InnerProductSpace ℝ E] in
theorem rounded_lip (hd : 0 < d) (u v : E) : rounded d u ≤ rounded d v + dist u v := by
  have h : ‖u‖ ≤ ‖v‖ + dist u v := by
    rw [dist_eq_norm]; linarith [norm_sub_norm_le u v]
  have hv := (rounded_bounds hd v).1
  have hs : rounded d v ^ 2 = ‖v‖ ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg ((norm_nonneg v).trans hv) dist_nonneg,?_⟩
  nlinarith [sq_le_sq₀ (norm_nonneg u) (by positivity) |>.mpr h,
    mul_le_mul_of_nonneg_right hv (dist_nonneg (x := u) (y := v))]

theorem good_cone (hd : 0 < d) (hL : 0 ≤ L) (y : E) (a : ℝ) :
    Good L (fun x ↦ a + L * rounded d (x-y)) := by
  constructor
  · exact contDiff_const.add (contDiff_const.mul
      ((((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)).add contDiff_const).sqrt
        (fun _ ↦ by positivity)))
  · intro x z
    have h := rounded_lip hd (x-y) (z-y)
    rw [dist_sub_right] at h
    linarith [mul_le_mul_of_nonneg_left h hL]

end ANNS.SmoothLipschitz
