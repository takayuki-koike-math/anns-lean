module

public import ANNS.ChapterI.SmoothLipschitzSoftMax
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! # Smooth functions with a fixed Lipschitz bound are closed under approximate finite maxima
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {L ε : ℝ}


def Good (L : ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ x y,f x ≤ f y + L * dist x y

theorem Good.neg (h : Good L f) : Good L (-f) := by
  refine ⟨h.1.neg,fun x y ↦ ?_⟩
  simp only [Pi.neg_apply]
  rw [dist_comm]
  linarith [h.2 y x]

theorem Good.sub_const (h : Good L f) (c : ℝ) : Good L (fun x ↦ f x - c) := by
  refine ⟨h.1.sub contDiff_const,fun x y ↦ ?_⟩
  linarith [h.2 x y]

theorem Good.soft (h : Good L f) (k : Good L g) {d : ℝ} (hd : 0 < d) :
    Good L (fun x ↦ SmoothLipschitz.soft d (f x) (g x)) := by
  constructor
  · unfold SmoothLipschitz.soft
    exact contDiff_const.mul ((((h.1.div_const d).exp).add
      ((k.1.div_const d).exp)).log (fun _ ↦ by positivity))
  · intro x y
    exact (soft_mono hd (h.2 x y) (k.2 x y)).trans_eq (soft_shift hd _ _ _)

theorem Good.sup (h : Good L f) (k : Good L g) (he : 0 < ε) :
    ∃ u : E → ℝ,Good L u ∧ ∀ x,max (f x) (g x) - ε ≤ u x ∧ u x ≤ max (f x) (g x) := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  let d := ε / log 2
  have hd : 0 < d := div_pos he hl
  refine ⟨_,(h.soft k hd).sub_const ε,fun x ↦ ?_⟩
  obtain ⟨hlb,hub⟩ := soft_bounds hd (f x) (g x)
  rw [show d * log 2 = ε from div_mul_cancel₀ _ hl.ne'] at hub
  exact ⟨sub_le_sub_right hlb _,sub_le_iff_le_add.mpr hub⟩

end ANNS.SmoothLipschitz
