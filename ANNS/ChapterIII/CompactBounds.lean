module

public import ANNS.ChapterIII.CompactSuprema

/-! # ANNS III.1, p.365. Equivalence of TVS and compact uniform boundedness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 410000

namespace ANNS.ChapterIII.CompactOpen

open Topology TopologicalSpace Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] (S : Submodule ℂ C(X,ℂ)) (K : CompactExhaustion X)

open Bornology
attribute [local instance] compacts

def UniformBounds (B : Set S) : Prop :=
  ∀ T : Set X, IsCompact T → ∃ M : ℝ, ∀ f ∈ B, ∀ x ∈ T, ‖f.val x‖ ≤ M

include K in
theorem vonN_iff {B : Set S} : IsVonNBounded ℂ B ↔ UniformBounds S B := by
  rw [(compact_seminorms S K).isVonNBounded_iff_seminorm_bounded]
  constructor
  · intro h T hT
    obtain ⟨j,hj⟩ := K.exists_superset_of_isCompact hT
    obtain ⟨M,hM,hf⟩ := h j
    exact ⟨M,fun f hf' x hx ↦ ((supNorm_le_iff S K j f hM.le).mp (hf f hf').le) x (hj hx)⟩
  · intro h j
    obtain ⟨M,hM⟩ := h _ (K.isCompact j)
    refine ⟨max 0 M + 1,by positivity,fun f hf ↦ lt_add_of_le_of_pos ?_ one_pos⟩
    exact (supNorm_le_iff S K j f (le_max_left _ _)).mpr fun x hx ↦
      (hM f hf x hx).trans (le_max_right _ _)

end ANNS.ChapterIII.CompactOpen
