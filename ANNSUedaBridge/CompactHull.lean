module

public import ANNSUedaBridge.OpenPresentation

/-! # ANNS IV.1.38. Excluding boundary points of a relatively compact open set. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Oka.Stein
namespace Shrinking
variable {X : Type} [TopologicalSpace X] {U : Opens X}

/-- Compactness of a holomorphic hull follows if each boundary point
can be excluded with one of the global functions defining the domain. -/
theorem compact_hull (A : Oka.Stein.Functions U) (hc : IsCompact (closure (U : Set X)))
    (sep : ∀ x ∈ closure (U : Set X),x ∉ U →
      ∃ (g : X → ℂ) (s : A.Global),ContinuousAt g x ∧
        ∀ y : U,A.val s y = g y ∧ ‖g y‖ < ‖g x‖)
    (K : Set U) (hk : IsCompact K) : IsCompact (A.hull K) := by
  let H := Subtype.val '' A.hull K
  have hs : H ⊆ (U : Set X) := image_subset_iff.mpr (fun x _ => x.property)
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  refine hc.of_isClosed_subset (isClosed_of_closure_subset ?_) (hs.trans subset_closure)
  intro x hx
  change x ∈ closure H at hx
  by_cases h : x ∈ U
  · refine ⟨⟨x,h⟩,(A.hull_closed K).closure_subset ?_,rfl⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact hx
  obtain ⟨g,s,hg,he⟩ := sep x (closure_mono hs hx) h
  obtain ⟨r,hr,hl⟩ : ∃ r : ℝ, (∀ y ∈ K,‖A.val s y‖ ≤ r) ∧ r < ‖g x‖ := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · exact ⟨-1,by simp [h0],lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _)⟩
    obtain ⟨y,hy,hm⟩ := hk.exists_isMaxOn h0 (A.continuous s).norm.continuousOn
    exact ⟨‖A.val s y‖,fun _ ht => hm ht,by rw [(he y).1]; exact (he y).2⟩
  have hp : ∀ᶠ y in 𝓝 x,r < ‖g y‖ := hg.norm.eventually (lt_mem_nhds hl)
  obtain ⟨y,⟨z,hz,rfl⟩,hy⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hp).exists
  exact ((not_lt_of_ge (hz s r hr)) ((he z).1.symm ▸ hy)).elim

end Shrinking

end
end ANNS.ChapterIV.JetTopology
