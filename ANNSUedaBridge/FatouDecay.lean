module

public import ANNSUedaBridge.FatouRootCount

/-! # ANNS III.3.16. Exact decay of the inverse branches on the right half-plane. -/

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

variable {F G f g : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

namespace Fatou
variable {R r s : ℝ} {U V : Set ℂ} {φ ψ T Z Φ : ℂ → ℂ}

open Parabolic
variable {d e : ℂ}

theorem branch_norm (k : ℕ) (d : ℂ) (hz : z ≠ 0) :
    ‖branch k d z‖ = ‖d‖ * (‖z‖ ^ (k:ℝ)⁻¹)⁻¹ := by
  have u : -(k:ℂ)⁻¹ = ((-(k:ℝ)⁻¹:ℝ):ℂ) := by simp
  rw [branch,norm_mul,Complex.norm_exp,u,Complex.re_ofReal_mul,Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz),← Real.exp_neg,neg_mul,mul_comm (k:ℝ)⁻¹]

theorem branch_limit (hk : 0 < k) (d : ℂ) :
    Tendsto (branch k d) right (𝓝 0) := by
  have u := tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop (show 0 < (k:ℝ)⁻¹ by positivity)).comp norm_right)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [mul_zero] using ((u.const_mul ‖d‖).congr'
    (ne_right.mono fun z hz => (branch_norm k d hz).symm))

theorem branch_chart (hk : 0 < k) (ha : a ≠ 0) (hd : d^k = center k a) (hR : 0 ≤ R) :
    Chart R (branch k d) (zeta k a) := by
  have t := dir_ne hk ha hd
  refine ⟨fun z hz => branch_regular _ _ (lt_of_le_of_lt hR hz),?_,
    fun _ hz => branch_left hk ha hd (half_ne hR hz),
    fun z _ => branch_ne t z,branch_limit hk _⟩
  intro z _
  exact analyticAt_const.div (analyticAt_id.pow k) (pow_ne_zero k (branch_ne t z))

end Fatou
end
end ANNS.ChapterIII.Dynamics
