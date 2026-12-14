module

public import ANNS.ChapterI.GreeneCompactPieces

/-! # Maximal filled components in each locally finite family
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


/-- Conditions that are preserved when passing to a subfamily. -/
structure Admissible (S : Set (Set M)) : Prop where
  compact : ∀ K ∈ S,IsCompact K
  connected : ∀ K ∈ S,IsConnected K
  removable : ∀ K ∈ S,∀ U : Set M,IsOpen U → IsConnected U → K ⊆ U → IsPreconnected (U \ K)
  finite : ∀ K : Set M,IsCompact K → {D ∈ S | (D ∩ K).Nonempty}.Finite

def Separated (S : Set (Set M)) := ∀ K ∈ S,∀ L ∈ S,K = L ∨ Disjoint K L

variable {S T : Set (Set M)}

theorem Admissible.mono (h : Admissible S) (ht : T ⊆ S) : Admissible T :=
  ⟨fun _ hk ↦ h.compact _ (ht hk),fun _ hk ↦ h.connected _ (ht hk),
    fun _ hk ↦ h.removable _ (ht hk),fun _ hk ↦
      (h.finite _ hk).subset (fun _ hx ↦ ⟨ht hx.1,hx.2⟩)⟩

theorem Admissible.maxima (h : Admissible S)
    (hn : ∀ K ∈ S,∀ L ∈ S,Disjoint K L ∨ K ⊆ L ∨ L ⊆ K) :
    ∃ T : Set (Set M),Admissible T ∧ Separated T ∧ ⋃₀ S ⊆ ⋃₀ T := by
  let T := {K ∈ S | ∀ L ∈ S,K ⊆ L → L ⊆ K}
  refine ⟨T,h.mono (fun _ hx ↦ hx.1),?_,?_⟩
  · intro K hK L hL
    rcases hn _ hK.1 _ hL.1 with hd|h1|h2
    · exact Or.inr hd
    · exact Or.inl (Subset.antisymm h1 (hK.2 _ hL.1 h1))
    · exact Or.inl (Subset.antisymm (hL.2 _ hK.1 h2) h2)
  · intro x hx
    obtain ⟨K,hK,hx⟩ := mem_sUnion.mp hx
    let F := {D ∈ S | (D ∩ {x}).Nonempty}
    obtain ⟨L,hL,hm⟩ := (h.finite {x} isCompact_singleton).exists_maximalFor id F
      ⟨K,hK,x,hx,rfl⟩
    have hxl : x ∈ L := by simpa only [inter_singleton_nonempty] using hL.2
    exact mem_sUnion.mpr ⟨L,⟨hL.1,fun D hD hle ↦ hm ⟨hD,x,hle hxl,rfl⟩ hle⟩,hxl⟩

end ANNS.GreeneWu
