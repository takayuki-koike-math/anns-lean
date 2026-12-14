module

public import ANNS.ChapterI.CompactCoercivity

/-! # The compact interpolation (Ehrling) estimate

A compact map into an intermediate space, followed by an injective
continuous map to a weaker space, gives an arbitrarily small coefficient
of the strong norm. This is proved by normalization and compactness.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology

namespace ANNS.CompactInterpolation

variable {V W H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem ehrling (j : V →L[ℂ] W) (q : W →L[ℂ] H)
    (hj : IsCompactOperator j) (hq : Injective q) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ v,‖j v‖ ≤ ε*‖v‖+C*‖q (j v)‖ := by
  by_contra h
  push Not at h
  have hex (n : ℕ) : ∃ u : V,ε*‖u‖+((n : ℝ)+1)*‖q (j u)‖ < ‖j u‖ := h _ (by positivity)
  choose u hu using hex
  have hpos (n : ℕ) : 0 < ‖j (u n)‖ := lt_of_le_of_lt (by positivity) (hu n)
  let v (n : ℕ) := (((‖j (u n)‖)⁻¹ : ℝ) : ℂ) • u n
  have hscale (n : ℕ) : ε*‖v n‖+((n : ℝ)+1)*‖q (j (v n))‖ < 1 := by
    have H := (div_lt_one (hpos n)).mpr (hu n)
    simp only [v,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hpos n))]
    convert H using 1; ring
  have hv (n : ℕ) : ‖j (v n)‖=1 := by
    simp only [v,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hpos n)),inv_mul_cancel₀ (hpos n).ne']
  have hvbound (n : ℕ) : ‖v n‖ ≤ 1/ε := by
    apply (le_div_iff₀ hε).mpr
    have hn : 0 ≤ ((n : ℝ)+1)*‖q (j (v n))‖ := by positivity
    nlinarith [hscale n]
  have hqbound (n : ℕ) : ‖q (j (v n))‖ ≤ 1/((n : ℝ)+1) := by
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    have hvn : 0 ≤ ε*‖v n‖ := mul_nonneg hε.le (norm_nonneg _)
    nlinarith [hscale n]
  have hlim : Tendsto (fun n ↦ q (j (v n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg _) hqbound tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K,hK,hsub⟩ := hj.image_closedBall_subset_compact (r := 1/ε)
  obtain ⟨w,_,φ,hφ,hw⟩ := hK.tendsto_subseq
    (fun n ↦ hsub ⟨v n,by simpa only [Metric.mem_closedBall,dist_zero_right] using hvbound n,rfl⟩)
  have hqw : q w=0 := tendsto_nhds_unique (q.continuous.tendsto w |>.comp hw) (hlim.comp hφ.tendsto_atTop)
  have hw0 : w=0 := hq (hqw.trans q.map_zero.symm)
  have hnorm : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have H : Tendsto (fun n ↦ ‖j (v (φ n))‖) atTop (𝓝 ‖w‖) := hw.norm
    have he : (fun n ↦ ‖j (v (φ n))‖)=(fun _ : ℕ ↦ (1 : ℝ)) := funext (fun n ↦ hv (φ n))
    rw [he,hw0,norm_zero] at H
    exact H
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

theorem absorb (j : V →L[ℂ] W) (q : W →L[ℂ] H) (P : V →L[ℂ] H)
    (hj : IsCompactOperator j) (hq : Injective q) {c : ℝ} (hc : 0 < c)
    (hb : ∀ v,‖v‖ ≤ c*(‖P v‖+‖j v‖)) :
    ∃ C : ℝ,0 < C ∧ ∀ v,‖v‖ ≤ C*(‖P v‖+‖q (j v)‖) := by
  obtain ⟨C,hC,hmid⟩ := ehrling j q hj hq (show 0 < 1/(2*c) by positivity)
  refine ⟨2*c*(C+1),by positivity,?_⟩
  intro v
  have h : ‖v‖ ≤ c*(‖P v‖+(1/(2*c)*‖v‖+C*‖q (j v)‖)) :=
    (hb v).trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (hmid v)) hc.le)
  have he : c*(‖P v‖+(1/(2*c)*‖v‖+C*‖q (j v)‖))=
      c*‖P v‖+‖v‖/2+c*C*‖q (j v)‖ := by field_simp [hc.ne']; ring
  rw [he] at h
  have hbase : ‖v‖ ≤ 2*c*‖P v‖+2*c*C*‖q (j v)‖ := by linarith
  have h₁ : 2*c*‖P v‖ ≤ 2*c*(C+1)*‖P v‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have h₂ : 2*c*C*‖q (j v)‖ ≤ 2*c*(C+1)*‖q (j v)‖ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  exact (hbase.trans (add_le_add h₁ h₂)).trans_eq (mul_add _ _ _).symm

end ANNS.CompactInterpolation
