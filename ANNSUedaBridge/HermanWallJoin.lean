module

public import ANNSUedaBridge.HermanWallRatio

/-! # ANNS III.3.11. A bounded interpolation over the real axis. -/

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
def WallReal (d : ℝ) (F : ℂ → ℂ) :=
  ∀ z : ℂ, |z.re| ≤ 1 → |z.im| ≤ d → F (conj z) = conj (F z)

def wallClip (d : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  if |z.re| ≤ 1 ∧ |z.im| ≤ d then F z else 0

def wallJoin (A d : ℝ) (F : ℂ → ℂ) := blend A (wallClip d F)

theorem WallReal.join_mirror (h : WallReal d F) (A : ℝ) (z : ℂ) :
    wallJoin A d F (conj z) = conj (wallJoin A d F z) := by
  have m (w : ℂ) : wallClip d F (conj w) = conj (wallClip d F w) := by
    rw [wallClip,wallClip,conj_re,conj_im,abs_neg]
    split
    next k => exact h w k.1 k.2
    rw [map_zero]
  simp only [wallJoin,blend,conj_re,map_add,map_mul,conj_ofReal,← m,map_sub]

theorem EdgeJet.clip_le (j : EdgeJet d 4 M F) (z : ℂ) : ‖wallClip d F z‖ ≤ M := by
  rw [wallClip]
  split
  next h =>
    apply (j.bound z (by linarith [h.1]) (by linarith [h.2])).trans
    exact mul_le_of_le_one_right j.nonneg (Real.exp_le_one_iff.mpr (by linarith [h.2]))
  rw [norm_zero]
  exact j.nonneg

theorem EdgeJet.wall_near (j : EdgeJet d 4 M F) (A : ℝ) (z : ℂ) :
    ‖wallJoin A d F z-z‖ ≤ M := by
  rw [wallJoin,blend,add_sub_cancel_left,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (j.clip_le _)
  rw [rise,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _
end Herman
end
end ANNS.ChapterIII.Dynamics
