module

public import ANNSUedaBridge.DilationWeight
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # ANNS IV.3.3. Convergence uniform on compact sets at dilation one. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Metric
namespace Homogeneous
variable {Y : Type*} [TopologicalSpace Y] {K : Set Y} {f : ℂ → Y → ℂ}

theorem coeff_bound {g : ℂ → ℂ} (n : ℕ) {M : ℝ} (h : DifferentiableOn ℂ g (closedBall 0 2))
    (hb : ∀ t ∈ sphere (0:ℂ) 2,‖g t‖ ≤ M) : ‖coeff n g‖ ≤ M * (1/2:ℝ)^n := by
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 2) (h.diffContOnCl_ball Subset.rfl) hb
  have hn : (0:ℝ) < n.factorial := by positivity
  rw [coeff,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn.le)).trans
  rw [← mul_div_assoc,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul,one_div,inv_pow,div_eq_mul_inv]

theorem hasSum_coeff {g : ℂ → ℂ} (h : DifferentiableOn ℂ g (closedBall 0 2)) :
    HasSum (fun n => coeff n g) (g 1) := by
  have h1 : (1:ℂ) ∈ ball (0:ℂ) 2 := by norm_num [mem_ball]
  simpa only [sub_zero,one_pow,one_mul,smul_eq_mul,coeff] using
    Complex.hasSum_taylorSeries_on_ball (h.mono ball_subset_closedBall) h1

/-- Uniform convergence on K, without a global bound on the domain. -/
theorem uniform (hk : IsCompact K)
    (h : ContinuousOn (uncurry f) (sphere (0:ℂ) 2 ×ˢ K))
    (hf : ∀ y ∈ K,DifferentiableOn ℂ (fun t => f t y) (closedBall 0 2)) :
    TendstoUniformlyOn (fun s : Finset ℕ => fun y => ∑ n ∈ s,coeff n (fun t => f t y))
      (f 1) atTop K := by
  obtain ⟨M,hM⟩ := ((isCompact_sphere (0:ℂ) 2).prod hk).exists_bound_of_continuousOn h
  have hu := tendstoUniformlyOn_tsum
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left M)
    (f := fun n y => coeff n (fun t => f t y)) (s := K) (fun n y hy =>
      coeff_bound n (hf y hy) (fun t ht => hM (t,y) ⟨ht,hy⟩))
  exact hu.congr_right (fun y hy => (hasSum_coeff (hf y hy)).tsum_eq)

end Homogeneous
end
end ANNS.ChapterIV.JetTopology
