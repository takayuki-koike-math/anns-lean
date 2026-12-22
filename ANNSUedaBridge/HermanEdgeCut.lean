module

public import ANNSUedaBridge.HermanEdgeSlice

/-! # ANNS III.3.11. Separating the two edges by continuous weights. -/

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
structure EdgeWeight (d c : ℝ) (g : ℝ → ℂ) : Prop where
  cont : Continuous g
  bound : ∀ y, ‖g y‖ ≤ 1
  width : ∀ y, g y ≠ 0 → |y| ≤ d+1
  centre : ∀ y, g y ≠ 0 → |y|+|y-c| ≤ d+2

def taper (d y : ℝ) := Real.smoothTransition (d+1-|y|)
def topWeight (d y : ℝ) : ℂ := (taper d y * Real.smoothTransition (y+1):ℝ)
def botWeight (d y : ℝ) : ℂ := (taper d y * (1 - Real.smoothTransition (y+1)):ℝ)

theorem taper_cont (d : ℝ) : Continuous (taper d) :=
  (Real.smoothTransition.contDiff (n:=⊤)).continuous.comp
    (continuous_const.sub continuous_id.abs)

theorem taper_off (u : d+1 ≤ |y|) : taper d y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem weights_inside (u : |y| ≤ d) : topWeight d y + botWeight d y = 1 := by
  rw [topWeight,botWeight,show taper d y = 1 from
    Real.smoothTransition.one_of_one_le (by linarith)]
  push_cast
  ring

theorem weights_bound (p : 0 ≤ x) (w : x ≤ 1) (d y : ℝ) :
    ‖((taper d y * x:ℝ):ℂ)‖ ≤ 1 := by
  have h : 0 ≤ taper d y := Real.smoothTransition.nonneg _
  have u : taper d y ≤ 1 := Real.smoothTransition.le_one _
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h p)]
  exact (mul_le_of_le_one_right h w).trans u
end Herman
end
end ANNS.ChapterIII.Dynamics
