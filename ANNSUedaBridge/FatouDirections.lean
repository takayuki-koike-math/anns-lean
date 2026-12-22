module

public import ANNSUedaBridge.FatouExactModel

/-! # ANNS III.3.16. Inverting the approximate coordinate on all branches. -/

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

/-- Unnormalized directions. The points d on the k rays are chosen by d^k = -1/(ka). -/
def branch (k : ℕ) (d z : ℂ) : ℂ := d * Complex.exp (-(k:ℂ)⁻¹ * Complex.log z)

theorem branch_ne (hd : d ≠ 0) (z : ℂ) : branch k d z ≠ 0 :=
  mul_ne_zero hd (Complex.exp_ne_zero _)

theorem branch_power (hk : 0 < k) (hd : d^k = center k a) (hz : z ≠ 0) :
    branch k d z ^ k = center k a / z := by
  have t : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [branch,mul_pow,hd,← Complex.exp_natCast_mul,← mul_assoc,mul_neg,mul_inv_cancel₀ t,
    neg_one_mul,Complex.exp_neg,Complex.exp_log hz,div_eq_mul_inv]

theorem branch_left (hk : 0 < k) (ha : a ≠ 0) (hd : d^k = center k a) (hz : z ≠ 0) :
    zeta k a (branch k d z) = z := by
  rw [zeta,branch_power hk hd hz,div_div_cancel₀ (center_ne hk ha)]

theorem branch_regular (k : ℕ) (d : ℂ) (hz : 0 < z.re) :
    AnalyticAt ℂ (branch k d) z := by
  have t := analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
  exact analyticAt_const.mul (analyticAt_const.mul t).cexp

theorem branch_derivative (k : ℕ) (d : ℂ) (hz : 0 < z.re) :
    HasDerivAt (branch k d) (branch k d z * (-(k:ℂ)⁻¹ * z⁻¹)) z := by
  have t := Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
  simpa only [branch,mul_assoc] using!
    ((t.const_mul (-(k:ℂ)⁻¹)).cexp.const_mul d)

end Fatou
end
end ANNS.ChapterIII.Dynamics
