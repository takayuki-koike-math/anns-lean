module

public import ANNS.ChapterIII.PartialFlags

/-! # Uniqueness of the relative barycentric expansion -/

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


theorem guards (h : Flag D σ) (hw : ∀ a ∈ σ, 0 < w a)
    (he : mean σ w = mean τ z) (hg : ∀ a ∈ τ, Guard D a) :
    ∀ a ∈ σ, Guard D a := by
  intro a ha i hi
  by_contra hn
  have h₀ : mean τ z i = 0 := Finset.sum_eq_zero (fun t ht => by
    simp [barycenter,show i ∉ t from fun e => hn (hg _ ht i e)])
  exact (h.positive hw ha hi).ne' ((congrFun he i).trans h₀)

theorem atom_value (h : Flag D σ) (hg : ∀ a ∈ σ, Guard D a) {i : ι}
    (hi : {i} ∈ σ) : mean σ w i = w {i} := by
  refine (Finset.sum_eq_single_of_mem {i} hi ?_).trans ?_
  · intro s hs hn
    obtain ⟨j,rfl⟩ := h.atom _ hs (hg _ hs)
    simp [barycenter,show i ≠ j from fun e => hn (by rw [e])]
  simp [barycenter]

theorem atoms (h : Flag D σ) (k : Flag D τ) (hw : ∀ a ∈ σ, 0 < w a)
    (he : mean σ w = mean τ z) (hg : ∀ a ∈ σ, Guard D a) (hk : ∀ a ∈ τ, Guard D a) : σ ⊆ τ := by
  intro s hs
  obtain ⟨i,rfl⟩ := h.atom _ hs (hg _ hs)
  by_contra hn
  have h₀ : mean τ z i = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    by_cases hi : i ∈ t
    · obtain ⟨j,rfl⟩ := k.atom _ ht (hk _ ht)
      exact (hn ((Finset.mem_singleton.mp hi).symm ▸ ht)).elim
    simp [barycenter,hi]
  exact (h.positive hw hs (Finset.mem_singleton_self i)).ne' ((congrFun he i).trans h₀)

theorem recover_weight (h : Flag D σ) (k : Flag D τ) (hz : ∀ a ∈ τ, 0 < z a)
    (hg : ¬ Guard D s) (hs : s ∈ σ) (hl : ∀ t ∈ σ, t ⊆ s) (ht : s ∈ τ)
    (he : mean σ w = mean τ z) : z s ≤ w s := by
  obtain ⟨i,hi,hx⟩ := h.exposed hg hl
  have hw : mean σ w i = w s * barycenter s i := by
    refine Finset.sum_eq_single_of_mem s hs ?_
    intro a ha hne
    have hh : i ∉ a := fun hi => hne (hx _ ha hi)
    simp [barycenter,hh]
  have h' := k.corner (fun a ha => (hz a ha).le) ht i
  rw [← he,hw] at h'
  exact le_of_mul_le_mul_right h' (barycenter_pos (h.ne _ hs) hi)

theorem recover {σ τ : Finset (Finset ι)} (h : Flag D σ) (k : Flag D τ)
    (hw : ∀ a ∈ σ, 0 < w a) (hz : ∀ a ∈ τ, 0 < z a)
    (he : mean σ w = mean τ z) : σ = τ ∧ ∀ t ∈ σ, w t = z t := by
  by_cases hg : ∀ s ∈ σ, Guard D s
  · have hg' := guards k hz he.symm hg
    have hs := atoms h k hw he hg hg'
    have ht := atoms k h hz he.symm hg' hg
    refine ⟨Finset.Subset.antisymm hs ht,?_⟩
    intro t h₀
    obtain ⟨i,rfl⟩ := h.atom _ h₀ (hg _ h₀)
    rw [← atom_value (w := w) h hg h₀,← atom_value (w := z) k hg' (hs h₀),he]
  obtain ⟨s,hs,hg',hl⟩ := h.top hg
  obtain ⟨t,ht,htg,hl'⟩ := k.top (fun he' => hg (guards h hw he he'))
  have hst := Finset.Subset.antisymm (h.lower hw hs he hl') (k.lower hz ht he.symm hl)
  subst t
  have hws := le_antisymm (recover_weight k h hw htg ht hl' hs he.symm)
    (recover_weight h k hz hg' hs hl ht he)
  have e : mean (σ.erase s) w = mean (τ.erase s) z := by
    funext i
    have he' := congrFun he i
    unfold mean at he' ⊢
    rw [← Finset.add_sum_erase _ _ hs,← Finset.add_sum_erase _ (fun t => z t * barycenter t i) ht,
      hws] at he'
    exact add_left_cancel he'
  obtain ⟨ha,hb⟩ := recover (h.mono (Finset.erase_subset _ _)) (k.mono (Finset.erase_subset _ _))
    (fun a hu => hw a (Finset.mem_erase.mp hu).2) (fun a hu => hz a (Finset.mem_erase.mp hu).2) e
  constructor
  · simpa only [Finset.insert_erase hs,Finset.insert_erase ht] using congrArg (insert s) ha
  intro a ha
  by_cases h : a = s
  · exact h ▸ hws
  exact hb a (Finset.mem_erase.mpr ⟨h,ha⟩)
termination_by σ.card
decreasing_by exact Finset.card_erase_lt_of_mem hs

theorem unique (h : Flag D σ) (k : Flag D τ) (hw : w ∈ closedFace σ)
    (hz : z ∈ closedFace τ) (he : mean σ w = mean τ z) : w = z := by
  obtain ⟨σ',hσ,hw'⟩ := carrier_exists hw
  obtain ⟨τ',hτ,hz'⟩ := carrier_exists hz
  rw [← mean_subset hσ hw'.1.2.1,← mean_subset hτ hz'.1.2.1] at he
  obtain ⟨rfl,hh⟩ := recover (h.mono hσ) (k.mono hτ) hw'.2 hz'.2 he
  funext a
  by_cases ha : a ∈ σ'
  · exact hh _ ha
  exact (hw'.1.2.1 _ ha).trans (hz'.1.2.1 _ ha).symm

end Adaptive
end ANNS.ChapterIII.Triangulations
