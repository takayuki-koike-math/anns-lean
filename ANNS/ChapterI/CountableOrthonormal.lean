module

public import ANNS.ChapterI.HilbertBasics
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # ANNS I.6.23 and its preceding existence statement

A CONS is represented by an orthonormal family with dense span, or by a
`HilbertBasis`. The index set is countable and may be finite or empty. No claim
that this is a Hamel basis is made; this is the terminology distinction in I.6.23.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace ANNS.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An orthonormal family in a separable Hilbert space has a countable index set.
Disjoint balls give the countability directly, including the finite-dimensional case. -/
theorem orthonormal_countable [TopologicalSpace.SeparableSpace H]
    {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) : Countable ι := by
  have hd : Pairwise (fun i j ↦ Disjoint (Metric.ball (v i) (1 / 2 : ℝ))
      (Metric.ball (v j) (1 / 2 : ℝ))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hn : ‖v i - v j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, hv.norm_eq_one, hv.norm_eq_one, hv.inner_eq_zero hij]
      norm_num
    have hdist : dist (v i) (v j) < 1 := by
      have htri := dist_triangle (v i) x (v j)
      have hx' : dist (v i) x < 1 / 2 := by simpa only [Metric.mem_ball, dist_comm] using hx
      have hy' : dist x (v j) < 1 / 2 := hy
      linarith
    rw [dist_eq_norm] at hdist
    nlinarith [norm_nonneg (v i - v j)]
  exact hd.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

end ANNS.Hilbert

namespace ANNS.ChapterI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- The CONS existence statement immediately before I.6.23, with a countable index set. -/
theorem hilbert_6_23_exists_countable_basis :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H), s.Countable ∧ (b : s → H) = Subtype.val := by
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ H
  let : Countable s := Hilbert.orthonormal_countable b.orthonormal
  exact ⟨s, b, Set.to_countable s, hb⟩

/-- I.6.23's CONS terminology means orthonormality and dense span, not a Hamel basis. -/
theorem remark_6_23_cons : ∃ s : Set H, s.Countable ∧
    Orthonormal ℂ (Subtype.val : s → H) ∧
      (Submodule.span ℂ s).topologicalClosure = ⊤ := by
  obtain ⟨s, b, hs, hb⟩ := hilbert_6_23_exists_countable_basis (H := H)
  refine ⟨s, hs, hb ▸ b.orthonormal, ?_⟩
  have h := b.dense_span
  simpa only [hb, Subtype.range_coe_subtype, ofPred_mem_eq] using h

end ANNS.ChapterI
