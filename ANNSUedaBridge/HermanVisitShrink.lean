module

public import ANNSUedaBridge.HermanVisitEnvelope

/-! # ANNS III.3.11. The orbit heights decay uniformly as the insertion depth increases. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
theorem shrink_ceiling (h : Irrational θ) (l : n < k) :
    shrink (alpha θ n)⁻¹ * ceiling θ (n+1) k ≤ ceiling θ n k := by
  rw [ceiling,ceiling,show k-n = k-(n+1)+1 by omega,pow_succ,mul_left_comm,
    mul_assoc _ (19/20:ℝ)]
  exact mul_le_mul_of_nonneg_left (shrink_weight h n) (by positivity)

theorem ceiling_vanish (θ : ℝ) (n : ℕ) :
    Tendsto (ceiling θ n) atTop (𝓝 0) := by
  have t : Tendsto (fun k : ℕ => (19/20:ℝ)^(k-n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 19/20)
      (by norm_num)).comp (show Tendsto (fun k : ℕ => k-n) atTop atTop from
        tendsto_atTop.mpr (fun b => (eventually_ge_atTop (b+n)).mono
          (fun k v => by change b ≤ k-n; omega)))
  unfold ceiling
  simpa only [zero_mul] using t.mul_const (alpha θ n + 7/10)
end Herman
end
end ANNS.ChapterIII.Dynamics
