module

public import ANNS.ChapterI.SmoothLipschitzLattice

/-! # Finite lower envelopes with an arbitrarily small upward error
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.SmoothLipschitz
open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {L ε : ℝ}


theorem Good.inf (h : Good L f) (k : Good L g) (he : 0 < ε) :
    ∃ u : E → ℝ,Good L u ∧ ∀ x,min (f x) (g x) ≤ u x ∧ u x ≤ min (f x) (g x) + ε := by
  obtain ⟨u,hu,he⟩ := h.neg.sup k.neg he
  refine ⟨_,hu.neg,fun x ↦ ?_⟩
  specialize he x
  have hm : max (-f x) (-g x) = -min (f x) (g x) := by
    rcases le_total (f x) (g x) with h|h
    · rw [min_eq_left h,max_eq_left (neg_le_neg h)]
    · rw [min_eq_right h,max_eq_right (neg_le_neg h)]
  simp only [Pi.neg_apply,hm] at he
  simp only [Pi.neg_apply]
  constructor <;> linarith [he.1,he.2]

theorem finite_envelope {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u : ι → E → ℝ) (hu : ∀ i ∈ s,Good L (u i)) (he : 0 < ε) :
    ∃ g : E → ℝ,Good L g ∧
      (∀ x,∃ i ∈ s,u i x ≤ g x) ∧ ∀ x i,i ∈ s → g x ≤ u i x + ε := by
  induction hs using Finset.Nonempty.cons_induction generalizing ε with
  | singleton i =>
    exact ⟨_,hu i (by simp),fun _ ↦ ⟨i,by simp,le_rfl⟩,by simp [he.le]⟩
  | cons i s hi hs ih =>
    obtain ⟨v,hv,hl,hr⟩ := ih (fun j hj ↦ hu j (Finset.mem_cons.mpr (.inr hj))) (half_pos he)
    obtain ⟨g,hg,hg'⟩ := (hu i (by simp)).inf hv (half_pos he)
    refine ⟨g,hg,fun x ↦ ?_,fun x j hj ↦ ?_⟩
    · obtain ⟨j,hj,h⟩ := hl x
      rcases le_total (u i x) (v x) with h₁|h₁
      · exact ⟨i,by simp,(min_eq_left h₁).symm.le.trans (hg' x).1⟩
      · exact ⟨j,Finset.mem_cons.mpr (.inr hj),h.trans ((min_eq_right h₁).symm.le.trans (hg' x).1)⟩
    · rcases Finset.mem_cons.mp hj with rfl|hj
      · linarith [(hg' x).2,min_le_left (u j x) (v x)]
      · linarith [(hg' x).2,min_le_right (u i x) (v x),hr x j hj]

end ANNS.SmoothLipschitz
