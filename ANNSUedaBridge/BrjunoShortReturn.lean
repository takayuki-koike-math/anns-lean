module

public import ANNSUedaBridge.BrjunoSeparation

/-! # ANNS III.3.12. Half of a convergent interval is enough for separation. -/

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

namespace Brjuno
open GenContFract Schroeder SmallCycles
variable {θ : ℝ} {k n m i j N : ℕ}

theorem return_bound (h : Irrational θ) (n : ℕ) :
    |denoms θ n * θ - (GenContFract.of θ).nums n| ≤ 1 / denoms θ (n+1) := by
  have hn := den_pos θ n
  have hn' := den_pos θ (n+1)
  have e := abs_sub_convs_le (infinite h n)
  rw [conv_eq_num_div_den] at e
  change |θ - (GenContFract.of θ).nums n / denoms θ n| ≤
    1 / (denoms θ n * denoms θ (n+1)) at e
  have u := mul_le_mul_of_nonneg_left e hn.le
  nth_rw 1 [← abs_of_pos hn] at u
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hn.ne'] at u
  refine u.trans_eq ?_
  field_simp

theorem return_lower (h : Irrational θ) (n : ℕ) {k : ℕ} (m : ℤ) (hk : 0 < k)
    (hu : 2 * (k:ℝ) ≤ denoms θ n) :
    1 / (2 * denoms θ n) ≤ |k * θ - m| := by
  have hp := den_pos θ n
  have hkp : 0 < (k:ℝ) := by positivity
  have d := separation h n m hk (by linarith)
  have e := (return_bound h n).trans (one_div_le_one_div_of_le hp
    (den_mono θ (Nat.le_succ n)))
  have b : (k:ℝ) * |denoms θ n * θ - (GenContFract.of θ).nums n| ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left e hkp.le).trans
    rw [mul_one_div]
    exact (div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 2)).mpr (by linarith)
  have t : (k:ℝ) * (GenContFract.of θ).nums n - m * denoms θ n =
      denoms θ n * (k * θ - m) - k * (denoms θ n * θ - (GenContFract.of θ).nums n) := by ring
  rw [t] at d
  have v := d.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hkp] at v
  rw [div_le_iff₀ (by positivity)]
  linarith

end Brjuno
end
end ANNS.ChapterIII.Dynamics
