module

public import ANNS.ChapterI.FundamentalGroups
public import Mathlib.Topology.Covering.Basic

/-! # ANNS I.7.2: the disconnected two-sheeted covering -/

@[expose] public section
noncomputable section
open Set Function Topology

namespace ANNS.AlgebraicTopology

variable (X : Type*) [TopologicalSpace X]
local instance : TopologicalSpace Bool := ⊥

/-- The projection from the two disjoint copies. -/
def twoSheetProjection : X ⊕ X → X := Sum.elim id id

/-- A global trivialization of the two copies with a discrete two-point fiber. -/
def twoSheetHomeomorph : (X ⊕ X) ≃ₜ (X × Bool) where
  toFun := Sum.elim (fun x ↦ (x, false)) (fun x ↦ (x, true))
  invFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨x, b⟩; cases b <;> rfl
  continuous_toFun := continuous_sum_dom.mpr
    ⟨continuous_id.prodMk continuous_const, continuous_id.prodMk continuous_const⟩
  continuous_invFun := continuous_prod_of_discrete_right.mpr (fun b ↦ by
    cases b
    · exact continuous_inl
    · exact continuous_inr)

omit [TopologicalSpace X] in
/-- The projection is onto, as required by ANNS's definition of a covering. -/
theorem twoSheetProjection_surjective : Surjective (twoSheetProjection X) :=
  fun x ↦ ⟨Sum.inl x, rfl⟩

/-- Each point has a globally trivial two-point fiber. -/
theorem twoSheetProjection_covering : IsCoveringMap (twoSheetProjection X) := by
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool)
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, ?_, ?_⟩
  · simp
  let e : (twoSheetProjection X ⁻¹' (univ : Set X)) ≃ₜ ↥(univ : Set X) × Bool :=
    ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ (X ⊕ X))).trans
      ((twoSheetHomeomorph X).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Bool)))
  refine ⟨e, ?_⟩
  intro z
  rcases z with ⟨z, hz⟩
  cases z <;> rfl

/-- The total space is disconnected whenever the base is nonempty. -/
theorem twoSheet_not_connected [Nonempty X] : ¬ ConnectedSpace (X ⊕ X) := by
  intro h
  let x : X := Classical.arbitrary X
  have hc : IsClopen (Set.range (Sum.inl : X → X ⊕ X)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases isClopen_iff.mp hc with he | he
  · have hm : Sum.inl x ∈ Set.range (Sum.inl : X → X ⊕ X) := ⟨x, rfl⟩
    rw [he] at hm
    exact hm
  · have hm : Sum.inr x ∈ Set.range (Sum.inl : X → X ⊕ X) := he.symm ▸ mem_univ _
    rcases hm with ⟨y, hy⟩
    cases hy

end ANNS.AlgebraicTopology
