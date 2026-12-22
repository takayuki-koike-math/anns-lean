module

public import ANNS.ChapterIII.NestedPanels

/-! # Barycentric flags relative to an induced subcomplex

A protected face is left unchanged. Its vertices appear as singleton
labels, followed by the usual chain of unprotected faces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adaptive

open Nested CWBridge

variable {σ τ : Finset (Finset ι)} {s t : Finset ι}
    {w z : Finset ι → ℝ} {D : Set ι}


def Guard (D : Set ι) (s : Finset ι) := ∀ i ∈ s, i ∈ D

structure Flag (D : Set ι) (σ : Finset (Finset ι)) : Prop where
  ne : ∀ s ∈ σ, s.Nonempty
  atom : ∀ s ∈ σ, Guard D s → ∃ i, s = {i}
  cmp : ∀ s ∈ σ, ∀ t ∈ σ, s ⊆ t ∨ t ⊆ s ∨ (Guard D s ∧ Guard D t)

theorem Guard.mono (h : Guard D s) (ht : t ⊆ s) : Guard D t :=
  fun i hi => h i (ht hi)

theorem Flag.mono (h : Flag D σ) (hs : τ ⊆ σ) : Flag D τ :=
  ⟨fun _ ht => h.ne _ (hs ht),fun _ ht => h.atom _ (hs ht),
    fun _ ht _ hu => h.cmp _ (hs ht) _ (hs hu)⟩

theorem Flag.le (h : Flag D σ) (hs : s ∈ σ) (ht : t ∈ σ)
    (hn : ¬ Guard D t) (hl : Guard D s ∨ s.card ≤ t.card) : s ⊆ t := by
  rcases h.cmp _ hs _ ht with he|he|he
  · exact he
  · exact hl.elim (fun g => (hn (g.mono he)).elim)
      (fun hc => (Finset.eq_of_subset_of_card_le he hc).symm.subset)
  exact (hn he.2).elim

theorem Flag.top (h : Flag D σ) (hn : ¬ ∀ t ∈ σ, Guard D t) :
    ∃ s ∈ σ, ¬ Guard D s ∧ ∀ t ∈ σ, t ⊆ s := by
  have hp : (σ.filter fun u => ¬ Guard D u).Nonempty := by
    obtain ⟨u,hu,he⟩ := not_forall.mp hn |>.imp fun _ h => not_forall.mp h
    exact ⟨u,Finset.mem_filter.mpr ⟨hu,he⟩⟩
  obtain ⟨s,hs,he⟩ := Finset.exists_max_image _ Finset.card hp
  obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hs
  exact ⟨s,hs,hn,fun t ht => h.le ht hs hn
    (or_iff_not_imp_left.mpr fun h => he t (Finset.mem_filter.mpr ⟨ht,h⟩))⟩

theorem Flag.exposed (h : Flag D σ) (hg : ¬ Guard D s) (hl : ∀ t ∈ σ, t ⊆ s) :
    ∃ i ∈ s, ∀ t ∈ σ, i ∈ t → t = s := by
  by_cases he : ∀ t ∈ σ.erase s, Guard D t
  · obtain ⟨i,hi,hn⟩ := not_forall.mp hg |>.imp fun _ h => not_forall.mp h
    exact ⟨i,hi,fun t ht hh => by_contra fun h => hn (he t (Finset.mem_erase.mpr ⟨h,ht⟩) i hh)⟩
  obtain ⟨t,ht,_,ht'⟩ := (h.mono (Finset.erase_subset _ _)).top he
  obtain ⟨hts,ht⟩ := Finset.mem_erase.mp ht
  have hh : ¬ s ⊆ t := fun h => hts (Finset.Subset.antisymm (hl t ht) h)
  obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp hh
  exact ⟨i,hi,fun u hu hiu => by_contra fun h =>
    hit (ht' u (Finset.mem_erase.mpr ⟨h,hu⟩) hiu)⟩

theorem Flag.corner (h : Flag D σ) (hw : ∀ s ∈ σ, 0 ≤ w s) (hs : s ∈ σ)
    (i : ι) : w s * barycenter s i ≤ mean σ w i :=
  Finset.single_le_sum (f := fun t => w t * barycenter t i)
    (fun t ht => mul_nonneg (hw t ht) ((barycenter_mem _ (h.ne _ ht)).1 _)) hs

theorem Flag.positive (h : Flag D σ) (hw : ∀ s ∈ σ, 0 < w s) (hs : s ∈ σ)
    {i : ι} (hi : i ∈ s) : 0 < mean σ w i :=
  (mul_pos (hw _ hs) (barycenter_pos (h.ne _ hs) hi)).trans_le
    (h.corner (fun t ht => (hw t ht).le) hs i)

theorem Flag.face (h : Flag D σ) (hw : w ∈ closedFace σ)
    (hl : ∀ t ∈ σ, t ⊆ s) : mean σ w ∈ closedFace s := by
  refine ⟨fun i => Finset.sum_nonneg fun t ht =>
    mul_nonneg (hw.1 t) ((barycenter_mem _ (h.ne _ ht)).1 i),fun _ hi => mean_zero hl hi,?_⟩
  unfold mean
  rw [Finset.sum_comm,← hw.2.2]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.mul_sum,(closedFace_mono (hl _ ht) (barycenter_mem _ (h.ne _ ht))).2.2,mul_one]

theorem Flag.lower (h : Flag D σ) (hw : ∀ s ∈ σ, 0 < w s) (hs : s ∈ σ)
    (he : mean σ w = mean τ z) (hl : ∀ t' ∈ τ, t' ⊆ t) : s ⊆ t :=
  fun _ hi => by_contra fun hn =>
    (h.positive hw hs hi).ne' ((congrFun he _).trans (mean_zero hl hn))

end Adaptive
end ANNS.ChapterIII.Triangulations
