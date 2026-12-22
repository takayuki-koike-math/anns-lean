module

public import ANNSUedaBridge.FlowExit

/-! # ANNS V.3.6. A compact range for all failed passages below a fixed score. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
open Real

theorem exit_cutoff (hu : ‖S.μ‖ = 1) (hR : 0 < R) (h : S.Core U R) (hL : 0 < L)
    (B : ℝ) : ∃ (N : ℕ) (a : ℝ), 0 < a ∧
      ∀ ⦃n z w⦄, S.Exit U R n z w → S.score L n z w ≤ B → n ≤ N ∧ a ≤ ‖w‖ := by
  let δ := S.τ.im / (2*L)
  have hd : 0 < δ := div_pos S.upper (by positivity)
  have he : L * δ = S.τ.im / 2 := by unfold δ; field_simp
  obtain ⟨r,hr,hp⟩ := S.transit hu hR h hd
  have ht := half_pos S.upper
  obtain ⟨N,hN⟩ := exists_nat_gt ((B + R^2 - L * log r) / (S.τ.im / 2))
  refine ⟨N,r / exp (δ*N),by positivity,?_⟩
  intro n z w hf hb
  have hk : r ≤ exp (δ*n)*‖w‖ := le_of_not_gt (fun hw => hf.fails (hp n w hw z hf.row))
  have hh := log_le_log hr hk
  rw [log_mul (exp_pos _).ne' (norm_ne_zero_iff.mpr hf.ne),log_exp] at hh
  have hq : (n:ℝ) < (N:ℝ) := by
    apply lt_of_le_of_lt _ hN
    rw [le_div_iff₀ ht]
    unfold score time at hb
    linarith only [mul_le_mul_of_nonneg_left hh hL.le,congrArg (· * (n : ℝ)) he,
      hb,pow_le_pow_left₀ (norm_nonneg w) hf.bound 2,hf.row.1]
  refine ⟨by exact_mod_cast hq.le,?_⟩
  rw [div_le_iff₀ (exp_pos _),mul_comm ‖w‖]
  exact hk.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq.le hd.le)) (norm_nonneg _))

end Data

end
end ANNS.ChapterIV.Suspension
