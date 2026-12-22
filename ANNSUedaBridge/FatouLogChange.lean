module

public import ANNSUedaBridge.FatouRays

/-! # ANNS III.3.16. The logarithm changes by o(1) in a translation step. -/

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

variable {E : ℂ → ℂ}

theorem log_distance (hR : 0 < R) (hz : z ∈ Half R) (hw : w ∈ Half R) :
    ‖Complex.log w - Complex.log z‖ ≤ R⁻¹ * ‖w-z‖ := by
  have t : ∀ u ∈ Half R, u ∈ Complex.slitPlane := fun _ hu =>
    Complex.mem_slitPlane_iff.mpr (.inl (hR.trans hu))
  refine (half_convex R).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => Complex.differentiableAt_log (t u hu)) ?_ hz hw
  intro u hu
  rw [(Complex.hasDerivAt_log (t u hu)).deriv,norm_inv]
  exact inv_anti₀ hR (half_norm hu).le

theorem increment_small (h : Tendsto (fun z => T z-z) right (𝓝 1)) :
    ∀ᶠ z in right, z.re + 1/2 ≤ (T z).re ∧ ‖T z-z‖ ≤ 2 := by
  have u := (Complex.continuous_re.continuousAt.tendsto.comp h).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < (1:ℂ).re))
  have v := h.norm.eventually (gt_mem_nhds (by norm_num : ‖(1:ℂ)‖ < 2))
  filter_upwards [u,v] with z hu hv
  change 1/2 < (T z-z).re at hu
  rw [Complex.sub_re] at hu
  exact ⟨by linarith,hv.le⟩

theorem log_increment (h : Tendsto (fun z => T z-z) right (𝓝 1)) :
    Tendsto (fun z => Complex.log (T z) - Complex.log z) right (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have t : Tendsto (fun z : ℂ => (z.re/2)⁻¹ * 2) right (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (re_right.atTop_div_const (by norm_num : (0:ℝ) < 2))).mul_const 2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  filter_upwards [increment_small h,half_right 0] with z ⟨u,v⟩ hz
  have p : 0 < z.re := hz
  exact (log_distance (show 0 < z.re/2 by linarith)
    (show z.re/2 < z.re by linarith) (show z.re/2 < (T z).re by linarith)).trans
      (mul_le_mul_of_nonneg_left v (by positivity))

end Fatou
end
end ANNS.ChapterIII.Dynamics
