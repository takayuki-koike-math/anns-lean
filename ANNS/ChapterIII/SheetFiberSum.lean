module

public import ANNS.ChapterIII.SheetContribution

/-! # ANNS III.2.99. The injective sheets count every point of a regular fiber once -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Slicing

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : Set E} {F : E → E} {v : E → ℂ}


def fiber (s : Set E) (F : E → E) (v : E → ℂ) (y z : E) : ℂ :=
  if z ∈ s ∧ F z = y then v z else 0

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sheet_fiber {U : ℕ → Set E} (hu : ∀ i,U i ⊆ s) (hi : ∀ i,InjOn F (U i))
    (hd : Pairwise (Disjoint on U)) {y : E}
    (hy : ∀ z ∈ s,F z = y → z ∈ ⋃ i,U i)
    (hs : Summable fun i ↦ sheet F v (U i) y) :
    HasSum (fiber s F v y) (∑' i,sheet F v (U i) y) := by
  let g (i : ℕ) := sheet F v (U i) y
  let l (i : support g) := invFunOn F (U i.val) y
  have hl (i : support g) : l i ∈ U i.val ∧ F (l i) = y := by
    apply invFunOn_pos
    by_contra hn
    exact i.property (indicator_of_notMem (show y ∉ F '' U i.val from hn) _)
  apply (hasSum_iff_hasSum_of_ne_zero_bij (f := fiber s F v y) (g := g) l ?_ ?_ ?_).mpr hs.hasSum
  · intro i j h
    apply Subtype.ext
    by_contra e
    exact disjoint_left.mp (hd e) (hl i).1 (h.symm ▸ (hl j).1 : l i ∈ U j.val)
  · intro z hz
    change fiber s F v y z ≠ 0 at hz
    unfold fiber at hz
    split at hz
    next h =>
      obtain ⟨i,hi'⟩ := mem_iUnion.mp (hy z h.1 h.2)
      have he : invFunOn F (U i) y = z := h.2 ▸ (hi i).leftInvOn_invFunOn hi'
      have hg : g i = v z := by
        change sheet F v (U i) y = _
        rw [sheet,
          indicator_of_mem (show y ∈ F '' U i from ⟨z,hi',h.2⟩),comp_apply,he]
      exact ⟨⟨i,show g i ≠ 0 by rwa [hg]⟩,he⟩
    exact False.elim (hz rfl)
  · intro i
    have hm : y ∈ F '' U i.val := ⟨l i,(hl i).1,(hl i).2⟩
    dsimp only [fiber,g,sheet]
    rw [ite_eq_left (show l i ∈ s ∧ F (l i) = y from ⟨hu _ (hl i).1,(hl i).2⟩),
      indicator_of_mem hm]
    rfl

end ANNS.ChapterIII.Slicing
