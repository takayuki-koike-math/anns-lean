module

public import ANNS.ChapterI.GreeneRunge

/-! # Geometric tails converge in the compact-open topology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}

namespace Blocks

variable (B : Blocks H) {u : ℕ → H}

theorem tail (hu : ∀ i,∀ x ∈ B.old i,|(u (i+1)).val x - (u i).val x| ≤ (1/2 : ℝ)^(i+1))
    {N n : ℕ} (hn : N ≤ n) {x : M} (hx : x ∈ B.old N) :
    |(u n).val x - (u N).val x| ≤ (1/2 : ℝ)^N - (1/2 : ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := hu n x (B.mono hn hx)
    rw [pow_succ] at h ⊢
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1,(abs_le.mp ih).1],
      by linarith [(abs_le.mp h).2,(abs_le.mp ih).2]⟩

theorem cauchy (hu : ∀ i,∀ x ∈ B.old i,|(u (i+1)).val x - (u i).val x| ≤ (1/2 : ℝ)^(i+1)) :
    CauchySeq (fun n ↦ (u n).val) := by
  rw [Metric.uniformity_basis_dist.compactConvergenceUniformity.cauchySeq_iff']
  rintro ⟨K,ε⟩ ⟨hK,hε⟩
  change 0 < ε at hε
  obtain ⟨i,hi⟩ := B.cofinal K hK
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨N,hN,hN'⟩ := ((eventually_ge_atTop i).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨N,fun n hn x hx ↦ ?_⟩
  change dist ((u n).val x) ((u N).val x) < ε
  rw [Real.dist_eq]
  exact (B.tail hu hn (B.mono hN (hi hx))).trans_lt
    (lt_of_le_of_lt (sub_le_self _ (by positivity)) hN')

theorem majorant [LocallyCompactSpace M] (hH : IsClosed (H : Set C(M,ℝ))) (c : ℕ → ℝ) :
    ∃ f : H,∀ i,∀ x ∈ B.block i,c i ≤ f.val x := by
  obtain ⟨u,hu⟩ := B.sequence c
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete (B.cauchy (u := u) (fun i ↦ (hu i).1))
  refine ⟨⟨f,hH.mem_of_tendsto hf (.of_forall (fun n ↦ (u n).property))⟩,?_⟩
  intro i x hx
  apply ge_of_tendsto (((ContinuousMap.evalCLM ℝ x).continuous.tendsto f).comp hf)
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  have h₁ := B.tail (u := u) (fun j ↦ (hu j).1) hn (B.retain i hx)
  have h₂ := (hu i).2 x hx
  have h₃ : (1/2 : ℝ)^(i+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change c i ≤ (u n).val x
  linarith [(abs_le.mp h₁).1,show 0 ≤ (1/2 : ℝ)^n by positivity]

end Blocks

end ANNS.GreeneWu
