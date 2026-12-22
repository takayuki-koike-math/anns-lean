module

public import ANNSUedaBridge.HermanMotionLoss

/-! # ANNS III.3.11. Uniform estimates on the full band, including both seams. -/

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
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
structure MotionBound (A d : ℝ) (F : ℂ → ℂ) : Prop where
  reg : AnalyticOnNhd ℂ F (band (d+4))
  small : ∀ z ∈ band (d+4), ‖F z-(z+A)‖ ≤ 1/1000000
  period : ∀ z ∈ band (d+4), F (z+1) = F z + 1
  real : ∀ z ∈ band (d+4), F (conj z) = conj (F z)

theorem BoundedLift.uniform_motion (a : BoundedLift V F A s)
    (l : 0 < M) (h : M ≤ 1/1000000) (v : d+edgeLoss M ≤ s) : MotionBound A d F := by
  have k := edgeLoss_lower M
  have b := band_mono (show d+4 ≤ s by linarith)
  refine ⟨a.hol.mono b,?_,fun z i => lift_period a.pos.le a.hol _ a.real z (b i),?_⟩
  · intro z i
    change |z.im| ≤ d+4 at i
    apply ((a.exponential (by linarith)).trans (edgeLoss_exp l v z)).trans
    exact (mul_le_of_le_one_right l.le (Real.exp_le_one_iff.mpr (by linarith))).trans h
  intro z i
  have t := a.mirror (b i)
  rw [motion,motion,map_sub,map_add,conj_ofReal] at t
  linear_combination t
end Herman
end
end ANNS.ChapterIII.Dynamics
