module

public import ANNS.ChapterI.GreeneMaximalParts

/-! # Completing a finite colour with a disjoint infinite subfamily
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
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}


variable {S T : Set (Set M)}

theorem Admissible.union (hs : Admissible S) (ht : Admissible T) : Admissible (S ∪ T) where
  compact D h := h.elim (hs.compact D) (ht.compact D)
  connected D h := h.elim (hs.connected D) (ht.connected D)
  removable D h := h.elim (hs.removable D) (ht.removable D)
  finite _ h := ((hs.finite _ h).union (ht.finite _ h)).subset fun _ hx ↦
    hx.1.elim (fun h ↦ Or.inl ⟨h,hx.2⟩) (fun h ↦ Or.inr ⟨h,hx.2⟩)

theorem Admissible.pad (hs : Admissible S) (hp : Separated S) (ht : Admissible T)
    (hq : Separated T) (hi : T.Infinite) :
    ∃ F : Set (Set M),F.Infinite ∧ Admissible F ∧ Separated F ∧ S ⊆ F := by
  by_cases h : S.Finite
  · let K := ⋃₀ S
    have hk : IsCompact K := h.isCompact_sUnion hs.compact
    let B := {D ∈ T | (D ∩ K).Nonempty}
    have hb : B.Finite := ht.finite _ hk
    have hd {D L} (hD : D ∈ S) (hL : L ∈ T \ B) : Disjoint D L :=
      disjoint_left.mpr fun x hx hx' ↦ hL.2 ⟨hL.1,x,hx',mem_sUnion.mpr ⟨D,hD,hx⟩⟩
    refine ⟨S ∪ (T \ B),(hi.sdiff hb).mono subset_union_right,hs.union (ht.mono sdiff_subset),
      ?_,subset_union_left⟩
    rintro D (hD|hD) L (hL|hL)
    · exact hp _ hD _ hL
    · exact Or.inr (hd hD hL)
    · exact Or.inr (hd hL hD).symm
    · exact hq _ hD.1 _ hL.1
  exact ⟨S,h,hs,hp,Subset.rfl⟩

theorem infinite_colour [NoncompactSpace M] {k : ℕ} (F : Fin k → Set (Set M))
    (ha : ∀ i,Admissible (F i)) (hc : ∀ x,∃ i,x ∈ ⋃₀ (F i)) :
    ∃ i,(F i).Infinite := by
  by_contra! h
  have he : ⋃ i,⋃₀ (F i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (hc x)
  have hk := isCompact_iUnion (fun i ↦ (h i).isCompact_sUnion (ha i).compact)
  rw [he] at hk
  obtain ⟨hn⟩ := (inferInstance : NoncompactSpace M)
  exact hn hk

end ANNS.GreeneWu
