module

public import ANNSUedaBridge.RotationAverages

/-! # ANNS V.3.6. The averaging error tends to zero on every trapped orbit. -/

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
namespace Germ
variable (G : Germ) {w : ℂ} {U : Set ℂ}

theorem defect (n : ℕ) (w : ℂ) :
    G.average n (G.e w) - G.multiplier * G.average n w =
      (n:ℂ)⁻¹ * (G.multiplier *
        (G.multiplier⁻¹ ^ n * (G.e : ℂ → ℂ)^[n] w - w)) := by
  have h := G.mean_succ n w
  simp only [meanSum] at h
  rw [add_comm w _,← eq_sub_iff_add_eq] at h
  unfold average
  rw [← mul_inv_cancel_left₀ G.nonzero (G.meanSum n (G.e w)),h]
  ring

theorem small_defect (h : G.Trapped w) (hu : ‖G.multiplier‖ = 1) :
    Tendsto (fun n => G.average n (G.e w) - G.multiplier * G.average n w)
      atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (1+1)) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const (1+1)
  refine squeeze_zero_norm (fun n => ?_) he
  rw [G.defect,norm_mul,norm_mul,hu,one_mul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_pow,norm_inv,hu,inv_one,one_pow,one_mul]
  exact add_le_add (h n).2 (h 0).2

end Germ

end
end ANNS.ChapterIV.Suspension
