module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Sets.Opens

/-! # Compact neighbourhood induction allowing a shrink before each union -/

@[expose] public section

open Set Topology TopologicalSpace

namespace ANNS.CompactNeighborhoodInduction

variable {M : Type*} [TopologicalSpace M] [LocallyCompactSpace M] [T2Space M]

theorem exists_open (P : Opens M → Prop) (hempty : P ⊥)
    (hunion : ∀ U V, P U → P V → ∀ U' V' : Opens M, U' ≤ U → V' ≤ V →
      (∃ L : Set M, IsCompact L ∧ (↑(U' ⊓ V' : Opens M) : Set M) ⊆ L ∧ L ⊆ (↑(U ⊓ V : Opens M) : Set M)) →
        P (U' ⊔ V'))
    {S : Set M} (hS : IsCompact S) (hloc : ∀ x ∈ S, ∃ U : Opens M, x ∈ U ∧ P U) :
    ∃ W : Opens M, S ⊆ W ∧ P W := by
  let Q : Set M → Prop := fun s ↦ ∃ K : Set M, IsCompact K ∧ s ⊆ K ∧ ∃ W : Opens M, K ⊆ W ∧ P W
  suffices H : Q S by
    obtain ⟨K,_,hK,W,hW,hP⟩ := H
    exact ⟨W,hK.trans hW,hP⟩
  apply hS.induction_on (p := Q)
  · exact ⟨∅,isCompact_empty,Subset.rfl,⊥,empty_subset _,hempty⟩
  · rintro s t hst ⟨K,hK,htK,h⟩
    exact ⟨K,hK,hst.trans htK,h⟩
  · rintro s t ⟨K,hK,hsK,U,hU,hPU⟩ ⟨L,hL,htL,V,hV,hPV⟩
    obtain ⟨B,hB,hKB,hBU⟩ := exists_compact_between hK U.isOpen hU
    obtain ⟨C,hC,hLC,hCV⟩ := exists_compact_between hL V.isOpen hV
    let U' : Opens M := ⟨interior B,isOpen_interior⟩
    let V' : Opens M := ⟨interior C,isOpen_interior⟩
    exact ⟨K ∪ L,hK.union hL,union_subset_union hsK htL,U' ⊔ V',union_subset_union hKB hLC,
      hunion U V hPU hPV U' V' (interior_subset.trans hBU) (interior_subset.trans hCV)
        ⟨B ∩ C,hB.inter_right hC.isClosed,inter_subset_inter interior_subset interior_subset,
          inter_subset_inter hBU hCV⟩⟩
  · intro x hx
    obtain ⟨U,hxU,hU⟩ := hloc x hx
    obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_between isCompact_singleton U.isOpen (singleton_subset_iff.mpr hxU)
    exact ⟨interior K,mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (hxK (mem_singleton x))),
      K,hK,interior_subset,U,hKU,hU⟩

end ANNS.CompactNeighborhoodInduction
