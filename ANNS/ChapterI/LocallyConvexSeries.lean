module

public import ANNS.ChapterI.FrechetOpenMapping
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Geometrically controlled series in the original locally convex uniformity

These estimates do not require a norm, or homogeneity of a compatible metric.
They are used by the correction series in ANNS I.6.56.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped Pointwise

namespace ANNS.LocallyConvexSeries

section Algebra
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- Finite sums of scaled convex sets have the sum of the scalar bounds. -/
theorem sum_mem_sum_smul {U : Set E} (hc : Convex ℝ U) (h0 : (0 : E) ∈ U)
    (s : Finset ι) (a : ι → ℝ) (x : ι → E)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hx : ∀ i ∈ s, x i ∈ a i • U) :
    (∑ i ∈ s, x i) ∈ (∑ i ∈ s, a i) • U := by
  classical
  revert ha hx
  induction s using Finset.induction with
  | empty =>
    intro _ _
    simp only [Finset.sum_empty]
    exact ⟨0, h0, zero_smul ℝ (0 : E)⟩
  | insert i s hi ih =>
    intro ha hx
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hc.add_smul (ha i (Finset.mem_insert_self _ _))
        (Finset.sum_nonneg (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)))]
    exact add_mem_add (hx i (Finset.mem_insert_self _ _))
      (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)))

/-- A total coefficient bound at most one puts the finite sum in the original set. -/
theorem sum_mem_of_smul_mem {U : Set E} (hU : AbsConvex ℝ U) (h0 : (0 : E) ∈ U)
    (s : Finset ι) (a : ι → ℝ) (x : ι → E)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hs : ∑ i ∈ s, a i ≤ 1)
    (hx : ∀ i ∈ s, x i ∈ a i • U) : (∑ i ∈ s, x i) ∈ U := by
  have hbound : (∑ i ∈ s, a i) • U ⊆ (1 : ℝ) • U :=
    hU.1.smul_mono (by simpa only [Real.norm_of_nonneg (Finset.sum_nonneg ha), norm_one] using hs)
  simpa only [one_smul] using hbound (sum_mem_sum_smul hU.2 h0 s a x ha hx)

end Algebra

/-- Every geometric tail starting at one or later has total mass at most one. -/
theorem half_geometric_tail_le_one {m n : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ i ≤ 1 := by
  have h := geom_sum_Ico_le_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num) (m := m) (n := n)
  have hp : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hm
  norm_num at h
  linarith

section Uniform
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- Eventual geometric control in every absolutely convex zero-neighborhood
implies Cauchy convergence of the partial sums, in the original uniformity. -/
theorem cauchySeq_of_eventual_half_control (x : ℕ → E)
    (hx : ∀ V ∈ 𝓝 (0 : E), AbsConvex ℝ V →
      ∀ᶠ n : ℕ in atTop, x (n + 1) - x n ∈ (1 / 2 : ℝ) ^ n • V) : CauchySeq x := by
  have hb := (nhds_hasBasis_absConvex ℝ E).comap (fun p : E × E ↦ p.1 - p.2)
  rw [← uniformity_eq_comap_nhds_zero_swapped E] at hb
  rw [hb.cauchySeq_iff']
  intro V hV
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx V hV.1 hV.2)
  let m := max N 1
  refine ⟨m, fun n hmn ↦ ?_⟩
  have hm1 : 1 ≤ m := le_max_right _ _
  have hsum : ∑ i ∈ Finset.Ico m n, (x (i + 1) - x i) = x n - x m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [Finset.sum_Ico_succ_top hmn, ih]
      abel
  change x n - x m ∈ V
  rw [← hsum]
  exact sum_mem_of_smul_mem hV.2 (mem_of_mem_nhds hV.1)
    (Finset.Ico m n) (fun i ↦ (1 / 2 : ℝ) ^ i) (fun i ↦ x (i + 1) - x i)
    (fun _ _ ↦ by positivity) (half_geometric_tail_le_one hm1)
    (fun i hi ↦ hN i ((le_max_left N 1).trans (Finset.mem_Ico.mp hi).1))

end Uniform
end ANNS.LocallyConvexSeries
