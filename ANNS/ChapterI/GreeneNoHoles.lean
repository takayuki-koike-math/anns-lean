module

public import ANNS.ChapterI.GreeneProper
public import Mathlib.Analysis.Normed.Module.Connected

/-! # The topological condition in Greene–Wu's Runge lemma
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

variable {M : Type*} [TopologicalSpace M] {K B V : Set M}

/-- The complement has no nonempty relatively compact clopen part. -/
def NoHoles (K : Set M) : Prop :=
  ∀ W : Set M,IsOpen W → W ⊆ Kᶜ → closure W ⊆ W ∪ K → IsCompact (closure W) → W = ∅

theorem noHoles_empty [PreconnectedSpace M] [NoncompactSpace M] : NoHoles (∅ : Set M) := by
  intro W ho _ hs hc
  rw [union_empty] at hs
  have he := Subset.antisymm hs subset_closure
  rw [he] at hc
  by_contra hn
  have hw : IsClopen W := ⟨isClosed_of_closure_subset hs,ho⟩
  rw [hw.eq_univ (ne_empty_iff_nonempty.mp hn)] at hc
  obtain ⟨h⟩ := (inferInstance : NoncompactSpace M)
  exact h hc

theorem NoHoles.attach (hk : NoHoles K) (hb : IsCompact B) (hc : IsClosed B)
    (hv : B ⊆ interior V) (hd : V ⊆ Kᶜ) (hs : IsPreconnected (V \ B)) :
    NoHoles (K ∪ B) := by
  intro W ho hw hf ht
  have hW : W ⊆ Kᶜ := fun _ hx h ↦ hw hx (Or.inl h)
  by_cases he : ((V \ B) ∩ W).Nonempty
  · have hsub : V \ B ⊆ W := by
      refine hs.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) ?_ he
      intro x hx
      by_cases hz : x ∈ closure W
      · rcases hf hz with h|h
        · exact Or.inl h
        · exact (h.elim (hd hx.1) hx.2).elim
      · exact Or.inr hz
    have hu : W ∪ B = W ∪ interior V := by
      refine Subset.antisymm (union_subset_union_right _ hv) ?_
      rintro x (hx|hx)
      · exact Or.inl hx
      by_cases ha : x ∈ B
      · exact Or.inr ha
      · exact Or.inl (hsub ⟨interior_subset hx,ha⟩)
    have hz : W ∪ B = ∅ := by
      refine hk _ (hu.symm ▸ ho.union isOpen_interior)
        (union_subset hW (hv.trans (interior_subset.trans hd))) ?_ ?_
      · rw [closure_union,hc.closure_eq]
        exact union_subset (hf.trans (by rw [union_comm K B,← union_assoc]))
          (subset_union_right.trans subset_union_left)
      · rw [closure_union,hc.closure_eq]
        exact ht.union hb
    exact eq_empty_of_subset_empty (subset_union_left.trans hz.subset)
  · refine hk W ho hW ?_ ht
    intro x hx
    rcases hf hx with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx (interior V) isOpen_interior (hv h)
      exact (he ⟨y,⟨interior_subset hy,fun h ↦ hw hy' (Or.inr h)⟩,hy'⟩).elim

end ANNS.GreeneWu
