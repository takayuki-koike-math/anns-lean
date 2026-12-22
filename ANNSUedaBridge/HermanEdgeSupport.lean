module

public import ANNSUedaBridge.HermanEdgeCut

/-! # ANNS III.3.11. Both weights are supported at the correct edge. -/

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
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem top_width (u : topWeight d y ≠ 0) : |y| ≤ d+1 := by
  by_contra! l
  exact u (by simp [topWeight,taper_off l.le])

theorem bot_width (u : botWeight d y ≠ 0) : |y| ≤ d+1 := by
  by_contra! l
  exact u (by simp [botWeight,taper_off l.le])

theorem top_weight (p : 0 ≤ d) : EdgeWeight d d (topWeight d) := by
  have a := (Real.smoothTransition.contDiff (n:=⊤)).continuous.comp
    (continuous_id.add (continuous_const (y:=(1:ℝ))))
  refine ⟨continuous_ofReal.comp ((taper_cont d).mul a),
    fun y => weights_bound (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) d y,
    fun _ => top_width,fun y h => ?_⟩
  have i : -1 < y := by
    by_contra! j
    exact h (by simp [topWeight,Real.smoothTransition.zero_of_nonpos
      (show y+1 ≤ 0 by linarith)])
  have b := abs_le.mp (top_width h)
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
    rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith
  rw [abs_of_nonpos h,abs_of_nonpos (by linarith : y-d ≤ 0)]
  linarith

theorem bot_weight (_p : 0 ≤ d) : EdgeWeight d (-d) (botWeight d) := by
  have a := (Real.smoothTransition.contDiff (n:=⊤)).continuous.comp
    (continuous_id.add (continuous_const (y:=(1:ℝ))))
  refine ⟨continuous_ofReal.comp ((taper_cont d).mul (continuous_const.sub a)),
    fun y => weights_bound (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (sub_le_self _ (Real.smoothTransition.nonneg _)) d y,
    fun _ => bot_width,fun y h => ?_⟩
  have i : y < 0 := by
    by_contra! j
    exact h (by simp [botWeight,Real.smoothTransition.one_of_one_le
      (show 1 ≤ y+1 by linarith)])
  have b := abs_le.mp (bot_width h)
  rw [abs_of_neg i]
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith
end Herman
end
end ANNS.ChapterIII.Dynamics
