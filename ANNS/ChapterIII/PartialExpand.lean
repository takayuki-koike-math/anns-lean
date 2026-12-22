module

public import ANNS.ChapterIII.PartialFlags
public import ANNS.ChapterIII.LabelProjection

/-! # Expansion in a relative barycentric flag -/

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


theorem expand (D : Set ι) {s : Finset ι} {x : ι → ℝ} (hp : ∀ i ∈ s, 0 < x i)
    (ho : ∀ i, i ∉ s → x i = 0) :
    ∃ σ w, Flag D σ ∧ (∀ t ∈ σ, t ⊆ s) ∧ (∀ t ∈ σ, 0 < w t) ∧
      (∀ t, t ∉ σ → w t = 0) ∧ mean σ w = x := by
  by_cases hg : Guard D s
  · let f (i : ι) : Finset ι := {i}
    have hi : Injective f := fun _ _ h => Finset.singleton_injective h
    refine ⟨s.image f,Descent.push f s x,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
    · intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.singleton_nonempty i
    · intro t ht _
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i,rfl⟩
    · intro t ht u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
      exact Or.inr (Or.inr ⟨hg.mono (Finset.singleton_subset_iff.mpr hi),
        hg.mono (Finset.singleton_subset_iff.mpr hj)⟩)
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.singleton_subset_iff.mpr hi
    · intro t ht
      obtain ⟨i,ha,rfl⟩ := Finset.mem_image.mp ht
      rw [Descent.push_value hi.injOn ha]
      exact hp _ ha
    · intro t ht
      exact Finset.sum_eq_zero fun j hj =>
        ite_eq_right fun e => ht (Finset.mem_image.mpr ⟨j,hj,e⟩)
    funext i
    unfold mean
    rw [Finset.sum_image hi.injOn]
    calc
      _ = ∑ j ∈ s, if i = j then x j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Descent.push_value hi.injOn hj]
        simp [barycenter,f]
      _ = _ := by
        by_cases h : i ∈ s
        · simp [h]
        simp [h,ho _ h]
  have hs : s.Nonempty := by
    obtain ⟨i,hi,_⟩ := not_forall.mp hg |>.imp fun _ h => not_forall.mp h
    exact ⟨i,hi⟩
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image x hs
  let t := s.filter fun i => x a < x i
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have hat : a ∉ t := by simp [t]
  have ht : t ⊂ s := ⟨hsub,fun he => hat (he ha)⟩
  let y := fun i => if i ∈ s then x i - x a else 0
  have hpos (i : ι) (hi : i ∈ t) : 0 < y i := by
    rw [show y i = x i - x a from ite_eq_left (hsub hi)]
    exact sub_pos.mpr (Finset.mem_filter.mp hi).2
  have hoff (i : ι) (hi : i ∉ t) : y i = 0 := by
    by_cases he : i ∈ s
    · have eq := le_antisymm (not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨he,h⟩))) (hmin i he)
      simp [y,he,eq]
    simp [y,he]
  obtain ⟨σ,w,hc,hl,hw,hz,he⟩ := expand D hpos hoff
  have hn : s ∉ σ := fun hs => ht.2 (hl s hs)
  have hc' : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  let z := fun u => if u = s then x a * s.card else w u
  have hz' (u : Finset ι) (hu : u ∈ σ) : z u = w u :=
    ite_eq_right (show u ≠ s from fun h => hn (h ▸ hu))
  refine ⟨insert s σ,z,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|h
    · exact hs
    exact hc.ne _ h
  · intro u hu h
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact (hg h).elim
    exact hc.atom _ hu h
  · intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl|hu'
    · rcases Finset.mem_insert.mp hv with rfl|hv'
      · exact Or.inl (Finset.Subset.refl _)
      exact Or.inr (Or.inl ((hl _ hv').trans hsub))
    rcases Finset.mem_insert.mp hv with rfl|hv'
    · exact Or.inl ((hl _ hu').trans hsub)
    exact hc.cmp _ hu' _ hv'
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu'
    · exact Finset.Subset.refl _
    exact (hl _ hu').trans hsub
  · intro u hu
    rcases Finset.mem_insert.mp hu with h|hu'
    · rw [h,show z s = x a * s.card from ite_eq_left rfl]
      exact mul_pos (hp a ha) hc'
    rw [hz' _ hu']
    exact hw _ hu'
  · intro u hu
    rw [Finset.mem_insert,not_or] at hu
    simp [z,hu.1,hz _ hu.2]
  funext i
  unfold mean
  have eq : (∑ u ∈ σ, z u * barycenter u i) = y i :=
    (Finset.sum_congr rfl (fun u hu => congrArg (· * barycenter u i) (hz' u hu))).trans (congrFun he i)
  rw [Finset.sum_insert hn,eq,show z s = x a * s.card from ite_eq_left rfl]
  by_cases hi : i ∈ s
  · simp only [barycenter,ite_eq_left hi,y,mul_assoc,mul_inv_cancel₀ hc'.ne',mul_one]
    ring
  simp [barycenter,hi,y,ho _ hi]
termination_by s.card
decreasing_by exact Finset.card_lt_card ht

theorem exists_mean (D : Set ι) {x : ι → ℝ} (h : Carried x s) :
    ∃ σ w, Flag D σ ∧ (∀ t ∈ σ, t ⊆ s) ∧ Carried w σ ∧ mean σ w = x := by
  obtain ⟨σ,w,hc,hl,hw,hz,rfl⟩ := expand D h.2 h.1.2.1
  refine ⟨σ,w,hc,hl,⟨⟨?_,hz,?_⟩,hw⟩,rfl⟩
  · intro t
    by_cases ht : t ∈ σ
    · exact (hw t ht).le
    exact (hz t ht).ge
  rw [← h.1.2.2]
  unfold mean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.mul_sum,(closedFace_mono (hl _ ht) (barycenter_mem _ (hc.ne _ ht))).2.2,mul_one]

end Adaptive
end ANNS.ChapterIII.Triangulations
