module

public import ANNS.ChapterI.GreeneEvaluation

/-! # I.8.66 — approximation of two constants suffices on each separated compact pair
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

variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}


/-- One colour of a cover. Only a scalar zero/one approximation on an old compact
and the next block is requested. The old compacts need not be metric balls. -/
structure Blocks (H : Submodule ℝ C(M,ℝ)) where
  old : ℕ → Set M
  block : ℕ → Set M
  finite : ∀ i,IsCompact (block i)
  mono : Monotone old
  cofinal : ∀ K : Set M,IsCompact K → ∃ i,K ⊆ old i
  retain : ∀ i,block i ⊆ old (i+1)
  approximate : ∀ i,∀ ε : ℝ,0 < ε → ∃ h : H,
    (∀ x ∈ old i,|h.val x| < ε) ∧ ∀ x ∈ block i,1 ≤ h.val x

namespace Blocks

variable (B : Blocks H)

theorem step (i : ℕ) (g : H) (c ε : ℝ) (hε : 0 < ε) :
    ∃ f : H,(∀ x ∈ B.old i,|f.val x - g.val x| < ε) ∧
      ∀ x ∈ B.block i,c ≤ f.val x := by
  obtain ⟨b,hb⟩ := (B.finite i).exists_bound_of_continuousOn g.val.continuous.continuousOn
  let t := max 1 (b+c)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨h,hu,hv⟩ := B.approximate i (ε / t) (div_pos hε ht)
  refine ⟨g + t • h,fun x hx ↦ ?_,fun x hx ↦ ?_⟩
  · change |g.val x + t*h.val x - g.val x| < ε
    rw [add_sub_cancel_left,abs_mul,abs_of_pos ht,mul_comm]
    exact (lt_div_iff₀ ht).mp (hu x hx)
  · change c ≤ g.val x + t*h.val x
    have h₁ := hb _ hx
    rw [Real.norm_eq_abs] at h₁
    have h₂ : t ≤ t*h.val x := le_mul_of_one_le_right ht.le (hv x hx)
    have h₃ : b+c ≤ t := le_max_right _ _
    linarith [(abs_le.mp h₁).1]

theorem sequence (c : ℕ → ℝ) : ∃ u : ℕ → H,∀ i,
    (∀ x ∈ B.old i,|(u (i+1)).val x - (u i).val x| ≤ (1/2 : ℝ)^(i+1)) ∧
    ∀ x ∈ B.block i,c i+1 ≤ (u (i+1)).val x := by
  choose f hf using fun i g ↦ B.step i g (c i+1) ((1/2 : ℝ)^(i+1)) (by positivity)
  let u : ℕ → H := Nat.rec 0 f
  exact ⟨u,fun i ↦ ⟨fun x hx ↦ ((hf i (u i)).1 x hx).le,(hf i (u i)).2⟩⟩

end Blocks

end ANNS.GreeneWu
