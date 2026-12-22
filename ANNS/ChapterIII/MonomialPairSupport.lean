module

public import ANNS.ChapterIII.MonomialPairPivot
public import Mathlib.Data.Fintype.Sets

/-! # ANNS III.2.71–72. Removing intersections on which no individual component is common -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open Set
open scoped Classical
set_option maxRecDepth 5000
variable {ι σ : Type} {E : Faces ι} {u v : ι → ℕ} {i j : ι}
variable {F : Faces (Option ι)} {C : Finset ι} {k l : ι} {N : ℕ}

variable {w : σ → ι → ℕ} {c : ι → ℕ}

/-- Realized intersections entirely in the support, using only components
which are not common to all terms. -/
def mixed (E : Faces ι) (w : σ → ι → ℕ) : Set (Set ι) :=
  {s | Hit w s ∧ (∀ i ∈ s, ¬ Common w i) ∧ ∃ a ∈ E, s ⊆ a}

theorem mixed_two [Nonempty σ] (h : (C : Set ι) ∈ mixed E w) : 2 ≤ C.card := by
  obtain ⟨p⟩ := ‹Nonempty σ›
  obtain ⟨i,hi,_⟩ := h.1 p
  have hn := h.2.1 i hi
  unfold Common at hn
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  obtain ⟨j,hj,hp⟩ := h.1 a
  have he : i ≠ j := by rintro rfl; omega
  exact (two he).trans (Finset.card_le_card (by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hi
    rwa [Finset.mem_singleton.mp hk]))

theorem mixed_ssubset (h : (C : Set ι) ∈ mixed E w) (t : Refines E C F) :
    mixed F (update C w) ⊂ (fun a => some '' a) '' mixed E w := by
  constructor
  · rintro b ⟨hb,hs,a,ha,hl⟩
    have he : none ∉ b := fun hn => hs _ hn h.1.common
    obtain ⟨s,hs',ho,_⟩ := t a ha
    refine ⟨some ⁻¹' b,⟨?_,?_,s,hs',fun i hi => ho i (hl hi)⟩,?_⟩
    · intro p
      obtain ⟨_|i,hi,hp⟩ := hb p
      · exact (he hi).elim
      exact ⟨i,hi,hp⟩
    · exact fun i hi => hs (some i) hi
    ext k
    cases k with
    | none => simp [he]
    | some i => simp
  intro hn
  have g := hn (mem_image_of_mem (fun a => some '' a) h)
  obtain ⟨a,ha,hl⟩ := g.2.2
  obtain ⟨_,_,_,_,i,hi,hf⟩ := t a ha
  exact hf (hl (mem_image_of_mem _ hi))

theorem mixed_drop [Finite ι] (h : (C : Set ι) ∈ mixed E w) (t : Refines E C F) :
    (mixed F (update C w)).ncard < (mixed E w).ncard :=
  (ncard_lt_ncard (mixed_ssubset h t)).trans_le (ncard_image_le (s := mixed E w))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
