module

public import ANNSUedaBridge.AbelHolomorphic

/-! # ANNS III.3.16. Summable distortion on translated half-planes. -/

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

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

def pSeries (C p : ℝ) (n : ℕ) := (C * 2^p) * ((n:ℝ)^p)⁻¹

theorem series_summable (C : ℝ) (hp : 1 < p) : Summable (pSeries C p) :=
  (Real.summable_nat_rpow_inv.mpr hp).mul_left _

theorem tail_quarter (C p : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∑' n, pSeries C p (n+N) ≤ 1/4 := by
  have t := tendsto_sum_nat_add (pSeries C p)
  obtain ⟨N,a,b⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  exact ⟨N,a,b.le⟩

theorem series_bound (hp : 1 < p) (hc : 0 ≤ C) (hn : 0 < N) (hR : (N:ℝ) ≤ 2*R)
    (hz : z ∈ Half (R+n/2)) : C * (‖z‖ ^ p)⁻¹ ≤ pSeries C p (n+N) := by
  have hu : 0 < (((n+N:ℕ):ℝ)/2) := by positivity
  have hv : ((n+N:ℕ):ℝ)/2 ≤ ‖z‖ := by
    rw [Nat.cast_add]
    linarith [half_norm hz]
  refine (mul_le_mul_of_nonneg_left
    (inv_anti₀ (Real.rpow_pos_of_pos hu p)
      (Real.rpow_le_rpow hu.le hv (by linarith : 0 ≤ p))) hc).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by norm_num),inv_div,pSeries,mul_assoc,div_eq_mul_inv]

end Fatou
end
end ANNS.ChapterIII.Dynamics
