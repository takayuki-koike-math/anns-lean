module

public import ANNS.ChapterIII.NestedWeights

/-! # Uniqueness of a positive barycentric expansion on a chain -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Nested

variable {σ τ : Finset (Finset ι)} {s t : Finset ι}
    {w z : Finset ι → ℝ} {c : ℝ}


theorem mass_positive (h : Chain σ) (hw : ∀ a ∈ σ, 0 < w a)
    (hs : s ∈ σ) {i : ι} (hi : i ∈ s) : 0 < mean σ w i :=
  (mul_pos (hw _ hs) (barycenter_pos (h.ne _ hs) hi)).trans_le
    (mean_corner h (fun t ht => (hw t ht).le) hs i)

theorem recover_top (h : Chain σ) (hw : ∀ a ∈ σ, 0 < w a)
    (hs : s ∈ σ) (hl' : ∀ b ∈ τ, b ⊆ t)
    (he : mean σ w = mean τ z) : s ⊆ t := by
  intro i hi
  by_contra hn
  exact (mass_positive h hw hs hi).ne' ((congrFun he i).trans (mean_zero hl' hn))

theorem recover_weight (h : Chain σ) (k : Chain τ) (hz : ∀ a ∈ τ, 0 < z a)
    (hs : s ∈ σ) (hl : ∀ t ∈ σ, t ⊆ s) (ht : s ∈ τ)
    (he : mean σ w = mean τ z) : z s ≤ w s := by
  obtain ⟨i,hi,hx⟩ := h.exposed hs hl
  have hw : mean σ w i = w s * barycenter s i := by
    refine Finset.sum_eq_single_of_mem s hs ?_
    intro a ha hne
    have hh : i ∉ a := fun hi => hne (hx _ ha hi)
    simp [barycenter,hh]
  have h' := mean_corner k (fun a ha => (hz a ha).le) ht i
  rw [← he,hw] at h'
  exact le_of_mul_le_mul_right h' (barycenter_pos (h.ne _ hs) hi)

theorem recover {σ τ : Finset (Finset ι)} (h : Chain σ) (k : Chain τ)
    (hw : ∀ a ∈ σ, 0 < w a) (hz : ∀ a ∈ τ, 0 < z a)
    (he : mean σ w = mean τ z) : σ = τ ∧ ∀ t ∈ σ, w t = z t := by
  rcases σ.eq_empty_or_nonempty with rfl|hn
  · have hτ : τ = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨s,hs⟩
      obtain ⟨i,hi⟩ := k.ne _ hs
      have hp := mass_positive k hz hs hi
      rw [← he] at hp
      simp [mean] at hp
    simp [hτ]
  obtain ⟨s,hs,hl⟩ := h.top hn
  have hn' : τ.Nonempty := by
    by_contra e
    rw [Finset.not_nonempty_iff_eq_empty.mp e] at he
    obtain ⟨i,hi⟩ := h.ne _ hs
    have hp := mass_positive h hw hs hi
    rw [he] at hp
    simp [mean] at hp
  obtain ⟨t,ht,hl'⟩ := k.top hn'
  have hst := Finset.Subset.antisymm (recover_top h hw hs hl' he)
    (recover_top k hz ht hl he.symm)
  subst t
  have hws := le_antisymm (recover_weight k h hw ht hl' hs he.symm)
    (recover_weight h k hz hs hl ht he)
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

theorem unique (h : Chain σ) (k : Chain τ) (hw : w ∈ closedFace σ)
    (hz : z ∈ closedFace τ) (he : mean σ w = mean τ z) : w = z := by
  obtain ⟨σ',hσ,hw'⟩ := carrier_exists hw
  obtain ⟨τ',hτ,hz'⟩ := carrier_exists hz
  rw [← mean_subset hσ hw'.1.2.1,← mean_subset hτ hz'.1.2.1] at he
  obtain ⟨rfl,hh⟩ := recover (h.mono hσ) (k.mono hτ) hw'.2 hz'.2 he
  funext a
  by_cases ha : a ∈ σ'
  · exact hh _ ha
  exact (hw'.1.2.1 _ ha).trans (hz'.1.2.1 _ ha).symm

end Nested
end ANNS.ChapterIII.Triangulations
