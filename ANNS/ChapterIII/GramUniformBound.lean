module

public import ANNS.ChapterIII.RealAlternatingExpansion

/-! # ANNS III.2.103. A uniform Gram estimate for every complex-valued real alternating form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

theorem gram_op (n p : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ (g : Alt n (p*2)) (L : H p →L[ℂ] H n),
    ‖g (fun i ↦ L (paired p i))‖ ≤ C * ‖g‖ * J L := by
  choose C hC hb using fun s : RealIndex n (p*2) ↦ bound p (realWord s)
  let t (s : RealIndex n (p*2)) := ∏ i,‖(paired n ∘ subtuple s) i‖
  have ht (s) : 0 ≤ t s := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨∑ s,t s * C s,Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht i) (hC i),?_⟩
  intro g L
  rw [expansion,Finset.sum_mul,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro s _
  rw [norm_mul]
  have he : ‖atBasis g s‖ ≤ ‖g‖ * t s := g.le_opNorm _
  exact (mul_le_mul he (hb s L) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (ht _))).trans_eq
    (by ring)

theorem gram_compact {X : Type} [TopologicalSpace X] {K : Set X}
    {g : X → Alt n (p*2)} (hk : IsCompact K) (hg : ContinuousOn g K) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ x ∈ K,∀ L : H p →L[ℂ] H n, ‖g x (fun i ↦ L (paired p i))‖ ≤ C * J L := by
  obtain ⟨B,hB,hb⟩ := gram_op n p
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hg
  refine ⟨B * max M 0,mul_nonneg hB (le_max_right _ _),?_⟩
  intro x hx L
  exact (hb _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) hB) (J_nonneg _))

end ANNS.ChapterIII.Bidegree.Frame
