module

public import ANNSUedaBridge.HermanLevelsScale

/-! # ANNS III.3.11. A uniform bound on scales and their sum at all base points. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
def stretchCost (L : ℝ) := 3 * Real.exp (3*L)

theorem stretch_pos (L : ℝ) : 0 < stretchCost L := by unfold stretchCost; positivity

structure ScaleControl (V : CircleDeg1Liftˣ) (k : ℕ) (t E M : ℝ) : Prop where
  smooth : SmoothPair V
  pos : 0 < t
  rate : 0 < E
  upper : 0 < M
  bound : ∀ a : ℝ, ∀ i < k, localScale V t a i ≤ E*M
  total : ∀ a : ℝ, ∑ i ∈ Finset.range k, localScale V t a i ≤ E

theorem Shortest.control (d : Shortest V H θ n x M) (s : SlopeBound V L) :
    ScaleControl V (delay θ (n+1)) (minLength V θ n x) (stretchCost L) M := by
  refine ⟨d.arc.smooth,d.lower,stretch_pos _,d.upper,fun a i h => ?_,fun a => ?_⟩
  · apply (d.speed_bound s h.le a).trans
    apply mul_le_mul _ (d.short _) (d.arc.offset_pos d.positive _).le (stretch_pos _).le
    unfold stretchCost
    linarith [Real.exp_pos (3*L)]
  apply (Finset.sum_le_sum (s:=Finset.range (delay θ (n+1))) (fun i l =>
    d.speed_bound s (Finset.mem_range.mp l).le a)).trans
  rw [← Finset.mul_sum,stretchCost,mul_comm]
  exact mul_le_mul_of_nonneg_right (d.arc.return_sum n a) (Real.exp_pos _).le
end Herman
end
end ANNS.ChapterIII.Dynamics
