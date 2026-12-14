module

public import ANNS.ChapterI.EllipticEstimateCore
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Removing the compact remainder from an injective elliptic estimate

This is the normalization and convergent-subsequence argument of I.8.33.
No lower bound for the operator is accepted as an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem normalized_countersequence (P : V →L[ℂ] H)
    (h : ¬ ∃ C : ℝ,0 < C ∧ ∀ v, ‖v‖ ≤ C*‖P v‖) :
    ∃ v : ℕ → V,(∀ n, ‖v n‖=1) ∧ Tendsto (fun n ↦ P (v n)) atTop (𝓝 0) := by
  push Not at h
  have hex (n : ℕ) : ∃ u : V,((n : ℝ)+1)*‖P u‖ < ‖u‖ := h _ (by positivity)
  choose u hu using hex
  have hpos (n : ℕ) : 0 < ‖u n‖ := lt_of_le_of_lt (by positivity) (hu n)
  let v (n : ℕ) := (((‖u n‖)⁻¹ : ℝ) : ℂ) • u n
  have hv (n : ℕ) : ‖v n‖=1 := by
    simp only [v,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hpos n)),inv_mul_cancel₀ (ne_of_gt (hpos n))]
  have hb (n : ℕ) : ‖P (v n)‖ ≤ 1/((n : ℝ)+1) := by
    have he : ‖P (v n)‖=‖P (u n)‖/‖u n‖ := by
      simp only [v,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hpos n)),div_eq_mul_inv,mul_comm]
    rw [he]
    apply le_of_lt
    apply (div_lt_div_iff₀ (hpos n) (by positivity : 0 < (n : ℝ)+1)).mpr
    nlinarith [hu n]
  refine ⟨v,hv,?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun n ↦ norm_nonneg _) hb tendsto_one_div_add_atTop_nhds_zero_nat

theorem coercive_of_compact_injective [CompleteSpace V] (j P : V →L[ℂ] H)
    (hc : IsCompactOperator j) (hi : Injective P)
    {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C) :
    ∃ D : ℝ,0 < D ∧ ∀ v, ‖v‖ ≤ D*‖P v‖ := by
  by_contra h
  obtain ⟨v,hv,hPv⟩ := normalized_countersequence P h
  obtain ⟨K,hK,hsub⟩ := hc.image_closedBall_subset_compact (r := (1 : ℝ))
  obtain ⟨y,_,φ,hφ,hlim⟩ := hK.tendsto_subseq
    (fun n ↦ hsub ⟨v n,by simp [Metric.mem_closedBall,dist_zero_right,hv n],rfl⟩)
  have hPsub := hPv.comp hφ.tendsto_atTop
  have hgraph : (y,0) ∈ Set.range (j.prod P) :=
    (graph_closed j P hC hest).mem_of_tendsto (hlim.prodMk_nhds hPsub)
      (Eventually.of_forall fun n ↦ ⟨v (φ n),rfl⟩)
  obtain ⟨w,hw⟩ := hgraph
  have hwP : P w=0 := congrArg Prod.snd hw
  have hw0 : w=0 := hi (hwP.trans P.map_zero.symm)
  have hy : y=0 := by simpa [hw0] using (congrArg Prod.fst hw).symm
  rw [hy] at hlim
  have he : Tendsto (fun n ↦ C*(‖P (v (φ n))‖+‖j (v (φ n))‖)) atTop (𝓝 0) := by
    simpa using (hPsub.norm.add hlim.norm).const_mul C
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto he
    (Eventually.of_forall fun n ↦ by simpa only [hv] using hest (v (φ n)))
  norm_num at hle

end ANNS.EllipticEstimate
