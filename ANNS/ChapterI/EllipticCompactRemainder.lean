module

public import ANNS.ChapterI.CompactCoercivity

/-! # Recovering an a priori estimate from a lower-order remainder

The compact map lands in the intermediate order, not the bottom order.
Injectivity of the final inclusion forces every subsequential limit to vanish.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology
open scoped ComplexOrder

namespace ANNS.EllipticEstimate

variable {S V W H : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem compact_remainder (J : S →ₗ[ℂ] V) (P : S →ₗ[ℂ] H)
    (L : V →L[ℂ] W) (R : W →L[ℂ] H) (hc : IsCompactOperator L) (hi : Injective R)
    (h : ∀ f : ℕ → S, Tendsto (fun t ↦ L (J (f t))) atTop (𝓝 0) →
      Tendsto (fun t ↦ P (f t)) atTop (𝓝 0) →
      Tendsto (fun t ↦ J (f t)) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, ‖J s‖ ≤ C * (‖P s‖ + ‖R (L (J s))‖) := by
  by_contra! hn
  choose f hf using fun n : ℕ ↦ hn ((n:ℝ)+1) (by positivity)
  have hp (n : ℕ) : 0 < ‖J (f n)‖ := lt_of_le_of_lt (by positivity) (hf n)
  let g := fun n ↦ ((‖J (f n)‖⁻¹ : ℝ) : ℂ) • f n
  have hg (n : ℕ) : ‖J (g n)‖ = 1 := by
    simp only [g,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hp n)),inv_mul_cancel₀ (hp n).ne']
  have ht : Tendsto (fun n ↦ ‖P (g n)‖ + ‖R (L (J (g n)))‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ by positivity) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    simp only [g,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hp n)),← mul_add]
    rw [inv_mul_eq_div]
    exact ((div_lt_div_iff₀ (hp n) (by positivity : 0 < (n:ℝ)+1)).mpr
      (by linarith [hf n])).le
  have hP : Tendsto (fun n ↦ P (g n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ le_add_of_nonneg_right (norm_nonneg _)) ht)
  have hR : Tendsto (fun n ↦ R (L (J (g n)))) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ le_add_of_nonneg_left (norm_nonneg _)) ht)
  obtain ⟨K,hK,hb⟩ := hc.image_closedBall_subset_compact (r := (1:ℝ))
  obtain ⟨y,_,φ,hφ,hy⟩ := hK.tendsto_subseq (x := fun n ↦ L (J (g n))) (fun n ↦
    hb ⟨_,by rw [Metric.mem_closedBall,dist_zero_right,hg],rfl⟩)
  have he : y = 0 := hi ((tendsto_nhds_unique ((R.continuous.tendsto y).comp hy)
    (hR.comp hφ.tendsto_atTop)).trans (map_zero R).symm)
  subst y
  have h₀ := (h (g ∘ φ) hy (hP.comp hφ.tendsto_atTop)).norm
  simp only [comp_apply,hg,norm_zero] at h₀
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h₀)

end ANNS.EllipticEstimate
