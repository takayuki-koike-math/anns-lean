module

public import ANNS.ChapterI.RegularHalfBall

/-! # Induction along an exhaustion via the first possible failure -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.RegularHalfBall

theorem all_levels (P : ℝ → Prop) (a : ℝ) (init : ∀ s ≤ a, P s)
    (limit : ∀ s : ℝ, (∀ t < s, P t) → P s)
    (step : ∀ s ≥ a, P s → ∃ b > s, ∀ t ≤ b, P t) : ∀ s, P s := by
  let D := {t | ¬ P t}
  have hl : a ∈ lowerBounds D := fun t ht ↦ le_of_not_ge (fun h ↦ ht (init t h))
  intro t
  by_contra h
  have hne : D.Nonempty := ⟨t,h⟩
  let s := sInf D
  have ha : a ≤ s := le_csInf hne hl
  have hs : P s := limit s (fun u hu ↦ by
    by_contra h'
    exact (not_le_of_gt hu) (csInf_le ⟨a,hl⟩ (show u ∈ D from h')))
  obtain ⟨b,hb,hb'⟩ := step s ha hs
  exact (not_le_of_gt hb) (le_csInf hne (fun x hx ↦ le_of_not_ge (fun h' ↦ hx (hb' x h'))))

variable {M : Type*} [TopologicalSpace M] {f : M → ℝ}

theorem compact_below (hf : Continuous f) (L : Set M) (hL : IsCompact L)
    (s : ℝ) (h : L ⊆ lower f hf s) : ∃ b < s, L ⊆ lower f hf b := by
  rcases L.eq_empty_or_nonempty with he | he
  · exact ⟨s-1,by linarith,he.symm ▸ empty_subset _⟩
  obtain ⟨x,hx,hm⟩ := hL.exists_isMaxOn he hf.continuousOn
  obtain ⟨b,hb,hbs⟩ := exists_between (show f x<s from h hx)
  exact ⟨b,hbs,fun _ hy ↦ lt_of_le_of_lt (hm hy) hb⟩

theorem compact_in_lower (hf : Continuous f) (L : Set M) (hL : IsCompact L) :
    ∃ b, L ⊆ lower f hf b := by
  rcases L.eq_empty_or_nonempty with he | he
  · exact ⟨0,he.symm ▸ empty_subset _⟩
  obtain ⟨x,hx,hm⟩ := hL.exists_isMaxOn he hf.continuousOn
  exact ⟨f x+1,fun _ hy ↦ lt_of_le_of_lt (hm hy) (lt_add_one _)⟩

theorem larger_lower (hf : Continuous f) (hsub : ∀ t : ℝ, IsCompact (f ⁻¹' Iic t))
    (s : ℝ) (U : Opens M) (hu : f ⁻¹' Iic s ⊆ U) : ∃ b > s, lower f hf b ≤ U := by
  let D := (f ⁻¹' Iic (s+1)) ∩ (U : Set M)ᶜ
  have hd : IsCompact D := (hsub _).inter_right U.isOpen.isClosed_compl
  rcases D.eq_empty_or_nonempty with he | he
  · refine ⟨s+1,lt_add_one _,?_⟩
    intro x hx
    by_contra h
    exact Set.notMem_empty x (he ▸ (show x ∈ D from ⟨le_of_lt hx,h⟩))
  obtain ⟨x,hx,hm⟩ := hd.exists_isMinOn he hf.continuousOn
  refine ⟨f x,lt_of_not_ge (fun h ↦ hx.2 (hu h)),?_⟩
  intro y hy
  by_contra h
  exact (not_le_of_gt (show f y<f x from hy))
    (hm (show y ∈ D from ⟨le_trans (le_of_lt hy) hx.1,h⟩))

end ANNS.RegularHalfBall
