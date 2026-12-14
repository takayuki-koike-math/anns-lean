module

public import ANNS.ChapterI.CompactNeighborhoodInduction
public import Mathlib.Topology.Separation.Hausdorff

/-! # Shrinking two neighbourhoods with prescribed overlap -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CompactNeighborhoodInduction

variable {M : Type*} [TopologicalSpace M] [T2Space M]

theorem shrink_overlap {K L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (U V R : Opens M) (hu : K ⊆ U) (hv : L ⊆ V) (hr : K ∩ L ⊆ R) :
    ∃ U' V' : Opens M, K ⊆ U' ∧ L ⊆ V' ∧ U' ≤ U ∧ V' ≤ V ∧ U' ⊓ V' ≤ R := by
  have hdis : Disjoint (K ∩ (R : Set M)ᶜ) (L ∩ (R : Set M)ᶜ) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 (hr ⟨hx.1,hy.1⟩)
  obtain ⟨A,B,hA,hB,hKA,hLB,hAB⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK.inter_right R.isOpen.isClosed_compl) (hL.inter_right R.isOpen.isClosed_compl) hdis
  refine ⟨U ⊓ (⟨A,hA⟩ ⊔ R),V ⊓ (⟨B,hB⟩ ⊔ R),?_,?_,inf_le_left,inf_le_left,?_⟩
  · intro x hx
    exact ⟨hu hx,or_iff_not_imp_right.mpr (fun h ↦ hKA ⟨hx,h⟩)⟩
  · intro x hx
    exact ⟨hv hx,or_iff_not_imp_right.mpr (fun h ↦ hLB ⟨hx,h⟩)⟩
  · intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hAB (hx.1.2.resolve_right hn) (hx.2.2.resolve_right hn)

end ANNS.CompactNeighborhoodInduction
