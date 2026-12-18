module

public import Oka.FiniteCohomology

/-! Compact induction with closed patches and shrinking around an intersection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompactSoft
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X : Type} [TopologicalSpace X] {U V W : Opens X} {K L Z : Set X}
variable {F G : AbSheaf X} {S : ShortComplex (AbSheaf X)}

private theorem patches_lc [T2Space X] [LocallyCompactSpace X] (k : IsCompact K) (Q : Set X → Prop)
    (empty : Q ∅)
    (union : ∀ A B : Set X, IsCompact A → IsCompact B → Q A → Q B → Q (A ∪ B))
    (localize : ∀ x ∈ K, ∃ U : Opens X, x ∈ U ∧
      ∀ A : Set X, IsCompact A → A ⊆ U → Q A) : Q K := by
  suffices h : ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ L ⊆ K ∧ Q L by
    obtain ⟨L,_,i,j,t⟩ := h
    exact (Subset.antisymm j i) ▸ t
  apply k.induction_on (p := fun T => ∃ L : Set X, IsCompact L ∧ T ⊆ L ∧ L ⊆ K ∧ Q L)
  · exact ⟨∅,isCompact_empty,Subset.rfl,empty_subset _,empty⟩
  · rintro A B l ⟨L,c,i,j,t⟩
    exact ⟨L,c,l.trans i,j,t⟩
  · rintro A B ⟨L,c,i,j,t⟩ ⟨W,d,h,g,s⟩
    exact ⟨L ∪ W,c.union d,union_subset_union i h,union_subset j g,union L W c d t s⟩
  · intro x hx
    obtain ⟨U,hp,h⟩ := localize x hx
    obtain ⟨L,c,l,i⟩ := exists_compact_subset U.isOpen hp
    have hK := k.inter_right c.isClosed
    exact ⟨K ∩ L,inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp l)),
      K ∩ L,hK,Subset.rfl,inter_subset_left,h _ hK (inter_subset_right.trans i)⟩


theorem patches [T2Space X] (k : IsCompact K) (Q : Set X → Prop)
    (empty : Q ∅)
    (union : ∀ A B : Set X, IsCompact A → IsCompact B → Q A → Q B → Q (A ∪ B))
    (localize : ∀ x ∈ K, ∃ U : Opens X, x ∈ U ∧
      ∀ A : Set X, IsCompact A → A ⊆ U → Q A) : Q K := by
  let _ := isCompact_iff_compactSpace.mp k
  suffices h : Q (Subtype.val '' (univ : Set K)) by
    simpa using h
  refine patches_lc isCompact_univ (fun S : Set K => Q (Subtype.val '' S))
    (by simpa using empty) ?_ ?_
  · intro A B ka kb a b
    rw [image_union]
    exact union _ _ (ka.image continuous_subtypeVal) (kb.image continuous_subtypeVal) a b
  intro x _
  obtain ⟨U,hx,h⟩ := localize x.val x.property
  refine ⟨⟨Subtype.val ⁻¹' U,U.isOpen.preimage continuous_subtypeVal⟩,hx,?_⟩
  intro A c i
  exact h _ (c.image continuous_subtypeVal) (image_subset_iff.mpr i)

theorem shrink [T2Space X] {A B : Set X} (ka : IsCompact A)
    (kb : IsCompact B) {U V W : Opens X}
    (a : A ⊆ U) (b : B ⊆ V) (w : A ∩ B ⊆ W) :
    ∃ P Q : Opens X, A ⊆ P ∧ B ⊆ Q ∧ P ≤ U ∧ Q ≤ V ∧ P ⊓ Q ≤ W := by
  have d : Disjoint (A \ W) (B \ W) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 (w ⟨hx.1,hy.1⟩)
  obtain ⟨S,T,oS,oT,hS,hT,e⟩ := SeparatedNhds.of_isCompact_isCompact
    (ka.diff W.isOpen) (kb.diff W.isOpen) d
  refine ⟨U ⊓ (⟨S,oS⟩ ⊔ W),V ⊓ (⟨T,oT⟩ ⊔ W),?_,?_,inf_le_left,inf_le_left,?_⟩
  · intro x hx
    exact ⟨a hx,or_iff_not_imp_right.mpr fun h => hS ⟨hx,h⟩⟩
  · intro x hx
    exact ⟨b hx,or_iff_not_imp_right.mpr fun h => hT ⟨hx,h⟩⟩
  · rintro x ⟨⟨_,hx|hx⟩,⟨_,hy|hy⟩⟩
    · exact (Set.disjoint_left.mp e hx hy).elim
    · exact hy
    · exact hx
    · exact hx
end Oka.Grauert.CompactSoft
