module

public import ANNSUedaBridge.AbelDirection

/-! # ANNS III.3.16. Scale of the orbit in the right half-plane. -/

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

variable {a d e : ℂ} {F : ℂ → ℂ}
open Parabolic

variable {T : ℂ → ℂ}

theorem orbit_scale (u : Advances T R) (hz : z ∈ Half R)
    (v : Tendsto (fun y => T y-y) right (𝓝 1)) :
    Tendsto (fun n : ℕ => T^[n] z / n) atTop (𝓝 1) := by
  have w : Tendsto (fun n : ℕ => T^[n+1] z - T^[n] z) atTop (𝓝 1) := by
    simpa only [comp_def,iterate_succ_apply'] using v.comp (u.tends hz)
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have t := w.cesaro_smul.add (h.smul_const z)
  rw [zero_smul,add_zero] at t
  apply t.congr'
  filter_upwards with n
  rw [Finset.sum_range_sub (fun i => T^[i] z),iterate_zero_apply,← smul_add,sub_add_cancel,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]

theorem scale_identity (hr : 0 < r) (hz : z ≠ 0) (k : ℕ) (d : ℂ) :
    branch k d (z / r) = (r ^ (k:ℝ)⁻¹) • branch k d z := by
  have t : branch k d z = branch k d (z / (r:ℂ)) * branch k 1 (r:ℂ) := by
    have p : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have w := Complex.log_mul_ofReal r hr (z / r) (div_ne_zero hz p)
    rw [div_mul_cancel₀ _ p,Complex.ofReal_log hr.le] at w
    rw [branch,branch,branch,w,mul_add,Complex.exp_add]
    ring
  rw [t,ray_image _ _ hr,Complex.real_smul,Complex.ofReal_inv]
  have hn : ((r ^ (k:ℝ)⁻¹:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hr (k:ℝ)⁻¹).ne'
  rw [one_mul,mul_left_comm,mul_inv_cancel₀ hn,mul_one]

end Fatou
end
end ANNS.ChapterIII.Dynamics
