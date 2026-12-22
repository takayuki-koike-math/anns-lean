module

public import ANNSUedaBridge.SmallCyclesLiminf

/-! # ANNS III.3.14–15, IV.7.4. Estimate (258) along the entire finite orbit. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


variable {K r : ℝ}

theorem orbit_bound {f : ℂ → ℂ} (hK : 1 < K) (ha : K < A) (hr : 0 < r)
    (h : ∀ y : ℂ, ‖y‖ < r → ‖f y‖ ≤ K * ‖y‖)
    (hw : A^n * ‖w‖ < r) {j : ℕ} (hj : j ≤ n) :
    ‖f^[j] w‖ ≤ K^j * ‖w‖ ∧ K^j * ‖w‖ < (K/A)^n * r ∧ (K/A)^n * r ≤ r := by
  have k₀ := zero_lt_one.trans hK
  have a₀ := k₀.trans ha
  have hm (i : ℕ) (hi : i ≤ n) : K^i * ‖w‖ < (K/A)^n * r := by
    have hu := mul_lt_mul_of_pos_left hw (pow_pos (div_pos k₀ a₀) n)
    rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ a₀.ne'] at hu
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hK.le hi) (norm_nonneg w)) hu
  have le : (K/A)^n * r ≤ r :=
    mul_le_of_le_one_left hr.le (pow_le_one₀ (div_pos k₀ a₀).le ((div_lt_one a₀).mpr ha).le)
  refine ⟨?_,hm j hj,le⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' := (Nat.le_succ j).trans hj
    have hb := ih hj'
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    exact (h _ (hb.trans_lt ((hm j hj').trans_le le))).trans
      (mul_le_mul_of_nonneg_left hb k₀.le)

namespace Normalized
variable (h : Normalized P d μ)
include h

theorem ratio (hu : ‖μ‖ = 1) (hK : 1 < K) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : ℂ, ‖y‖ < r → ‖value P y‖ ≤ K * ‖y‖ := by
  have ht : Tendsto (fun y => value P y / y) (𝓝[≠] (0:ℂ)) (𝓝 μ) := by
    rw [← h.tangent]
    apply (P.hasDerivAt 0).tendsto_slope.congr'
    exact Eventually.of_forall fun y => by rw [slope_def_field,h.fixed,sub_zero,sub_zero]; rfl
  have hh := ht.norm.eventually (gt_mem_nhds (hu.trans_lt hK))
  rw [eventually_nhdsWithin_iff] at hh
  obtain ⟨r,hr,hq⟩ := Metric.eventually_nhds_iff_ball.mp hh
  refine ⟨r,hr,fun y hy => ?_⟩
  by_cases he : y = 0
  · simp [he,value,h.fixed]
  have h' : ‖value P y / y‖ < K := hq y (by simpa using hy) he
  rw [norm_div] at h'
  exact ((div_lt_iff₀ (norm_pos_iff.mpr he)).mp h').le

end Normalized

end
end ANNS.ChapterIII.SmallCycles
