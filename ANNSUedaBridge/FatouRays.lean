module

public import ANNSUedaBridge.FatouDecay

/-! # ANNS III.3.16. Distinct petals and radial segments in their prescribed directions. -/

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

theorem ray_image (k : ℕ) (d : ℂ) (hr : 0 < r) :
    branch k d (r:ℂ) = d * (((r ^ (k:ℝ)⁻¹)⁻¹:ℝ):ℂ) := by
  have he : -(k:ℂ)⁻¹ * Complex.log r = ((-(Real.log r * (k:ℝ)⁻¹):ℝ):ℂ) := by
    rw [← Complex.ofReal_log hr.le]
    push_cast
    ring
  rw [branch,he,← Complex.ofReal_exp,Real.rpow_def_of_pos hr,Real.exp_neg]

theorem ray_inside (hk : 0 < k) (d : ℂ) (R : ℝ) :
    ∀ᶠ (t : ℝ) in 𝓝[>] 0, d * (t:ℂ) ∈ branch k d '' Half R := by
  have h := (tendsto_pow_atTop hk.ne').comp
    (tendsto_inv_nhdsGT_zero : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop)
  filter_upwards [h.eventually (eventually_gt_atTop R),self_mem_nhdsWithin] with t ht hpos
  have p : 0 < t := hpos
  refine ⟨((t⁻¹^k:ℝ):ℂ),ht,?_⟩
  rw [ray_image k d (by positivity),← Real.rpow_natCast_mul (by positivity),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),Real.rpow_one,inv_inv]

theorem branch_disjoint (hk : 0 < k) (ha : a ≠ 0)
    (hd : d^k = center k a) (he : e^k = center k a)
    (hu : d ≠ e) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    Disjoint (branch k d '' Half R) (branch k e '' Half r) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,ht⟩
  have t := (branch_left hk ha he (half_ne hr hw)).symm.trans
    ((congrArg (zeta k a) ht).trans (branch_left hk ha hd (half_ne hR hz)))
  subst w
  exact hu (mul_right_cancel₀ (Complex.exp_ne_zero _) ht.symm)

end Fatou
end
end ANNS.ChapterIII.Dynamics
