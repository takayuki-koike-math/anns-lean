module

public import ANNS.ChapterI.GardingConcentration

/-! # Compact remainder argument for non-symmetric real quadratic energies

Applying the concentration criterion to a second, rescaled sequence controls the order-zero norm even when E has no sign.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology

namespace ANNS.EllipticEstimate

variable {S V W H : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup H] [NormedSpace ℂ H]


theorem coercivity (J : S →ₗ[ℂ] V) (L : V →L[ℂ] W) (R : W →L[ℂ] H) (E : S → ℝ)
    (hj : Injective J) (hc : IsCompactOperator L) (hi : Injective R)
    (hE : ∀ s (c : ℝ),E ((c:ℂ) • s) = c^2 * E s) (h : Concentration J L E) :
    ∃ c : ℝ,0 < c ∧ ∃ D : ℝ,0 < D ∧ ∀ s : S,
      c * ‖J s‖^2 ≤ E s + D * ‖R (L (J s))‖^2 := by
  by_contra! hn
  obtain ⟨f,hf,hb⟩ := bad_family J (R.comp L) E hj hE hn
  let g := fun t ↦ (invScale t:ℂ) • f t
  have hg (t) : ‖J (g t)‖ = invScale t := by
    rw [show J (g t) = _ from map_smul J _ _,norm_smul,hf,mul_one,
      Complex.norm_of_nonneg (invScale_pos t).le]
  have hz : Tendsto (fun t ↦ J (g t)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simp_rw [hg]; exact invScale_tendsto)
  have hz' : Tendsto (fun t ↦ L (J (g t))) atTop (𝓝 0) := by
    simpa only [map_zero,comp_def] using (L.continuous.tendsto 0).comp hz
  obtain ⟨z,hz₀,hz₁,_⟩ := h g (fun t ↦ (hg t).le.trans (invScale_le t)) hz'
  have hu : Tendsto (fun t ↦ ‖R (L (J (f t)))‖^2) atTop (𝓝 0) := by
    have hh := ((invScale_tendsto.pow 2).mul invScale_tendsto).sub hz₁
    simp only [mul_zero,sub_zero] at hh
    refine squeeze_zero (fun _ ↦ sq_nonneg _) ?_ hh
    intro t
    have hh' := mul_le_mul_of_nonneg_left (hb t) (sq_nonneg (invScale t))
    rw [mul_add,← mul_assoc (invScale t ^ 2) (invScale t ^ 2)⁻¹,
      mul_inv_cancel₀ (pow_ne_zero _ (invScale_pos t).ne'),one_mul,
      ContinuousLinearMap.comp_apply] at hh'
    dsimp only [g]
    rw [hE]
    linarith only [hh',hz₀ t]
  have hR : Tendsto (fun t ↦ R (L (J (f t)))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hu.sqrt
  obtain ⟨K,hK,hk⟩ := hc.image_closedBall_subset_compact (r := (1:ℝ))
  obtain ⟨y,_,φ,hφ,hy⟩ := hK.tendsto_subseq (x := fun t ↦ L (J (f t))) (fun t ↦
    hk ⟨_,by rw [Metric.mem_closedBall,dist_zero_right,hf],rfl⟩)
  have he : y = 0 := hi ((tendsto_nhds_unique ((R.continuous.tendsto y).comp hy)
    (hR.comp hφ.tendsto_atTop)).trans (map_zero R).symm)
  subst y
  obtain ⟨v,hv,ht,hv'⟩ := h (f ∘ φ) (fun _ ↦ (hf _).le) hy
  have h₀ : Tendsto v atTop (𝓝 0) := by
    have hs := (invScale_tendsto.comp hφ.tendsto_atTop).sub ht
    rw [sub_zero] at hs
    refine squeeze_zero hv ?_ hs
    intro t
    have he' := le_trans (le_add_of_nonneg_right (show
      0 ≤ (invScale (φ t) ^ 2)⁻¹ * ‖R.comp L (J (f (φ t)))‖^2 by positivity)) (hb (φ t))
    dsimp only [comp_def]
    linarith only [he']
  have ht' := (hv' h₀).norm
  simp only [comp_apply,hf,norm_zero] at ht'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht')

end ANNS.EllipticEstimate
