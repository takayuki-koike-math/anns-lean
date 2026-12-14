module

public import ANNS.ChapterI.ShrinkingCovers

/-! # ANNS II.3.114: simultaneous shrinking for arbitrary finite tuples

This extends the already proved Mini-Exercise I.3.10, whose proof follows the
Appendix pp. 797–799. The finite union of all closed bad intersections misses
the compact set, so it can be removed at once. The conclusion retains ANNS's
full closure containment, stronger than the trace-only containment in Stacks
0CY5; regularity suffices. No external Stacks code is imported.
-/

@[expose] public section
open Set Topology

namespace ANNS.ChapterII
variable {X ι : Type*} [TopologicalSpace X] [RegularSpace X] [Finite ι]

/-- ANNS II.3.114, all ordered tuples, including repeated indices and p = 0. -/
theorem lemma_3_114 {Z : Set X} (hZ : IsCompact Z) (p : ℕ)
    (U : ι → Set X) (hU : ∀ j,IsOpen (U j)) (hcover : Z ⊆ ⋃ j,U j)
    (W : (Fin (p+1) → ι) → Set X) (hW : ∀ σ,IsOpen (W σ))
    (htrace : ∀ σ,W σ ∩ Z=(⋂ k,U (σ k)) ∩ Z) :
    ∃ V : ι → Set X,(∀ j,IsOpen (V j)) ∧ Z ⊆ ⋃ j,V j ∧
      (∀ j,closure (V j) ⊆ U j) ∧ ∀ σ : Fin (p+1) → ι,(⋂ k,V (σ k)) ⊆ W σ := by
  obtain ⟨P,hPo,hPc,hPU⟩ := ShrinkingCovers.shrink_compact_cover hZ U hU hcover
  let bad : (Fin (p+1) → ι) → Set X := fun σ ↦ closure ((⋂ k,P (σ k)) \ W σ)
  have hbad (σ : Fin (p+1) → ι) : bad σ ∩ Z=∅ := by
    have hb : bad σ ⊆ (⋂ k,closure (P (σ k))) \ W σ :=
      closure_minimal
        (fun _ hx ↦ ⟨mem_iInter.mpr (fun k ↦ subset_closure (mem_iInter.mp hx.1 k)),hx.2⟩)
        ((isClosed_iInter (fun _ ↦ isClosed_closure)).sdiff (hW σ))
    apply subset_empty_iff.mp
    rintro x ⟨hx,hz⟩
    have hn := hb hx
    have hw : x ∈ W σ ∩ Z := by
      rw [htrace]
      exact ⟨mem_iInter.mpr (fun k ↦ hPU _ (mem_iInter.mp hn.1 k)),hz⟩
    exact hn.2 hw.1
  let B : Set X := ⋃ σ,bad σ
  have hBc : IsClosed B := isClosed_iUnion_of_finite (fun _ ↦ isClosed_closure)
  have hBZ : ∀ x ∈ Z,x ∉ B := by
    intro x hx hxb
    obtain ⟨σ,hσ⟩ := mem_iUnion.mp hxb
    exact notMem_empty x (hbad σ ▸ (show x ∈ bad σ ∩ Z from ⟨hσ,hx⟩))
  refine ⟨fun j ↦ P j \ B,fun j ↦ (hPo j).sdiff hBc,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hPc hx)
    exact mem_iUnion.mpr ⟨j,hj,hBZ x hx⟩
  · exact fun j ↦ (closure_mono sdiff_subset).trans (hPU j)
  · intro σ x hx
    by_contra hn
    exact (mem_iInter.mp hx 0).2 (mem_iUnion.mpr
      ⟨σ,subset_closure ⟨mem_iInter.mpr (fun k ↦ (mem_iInter.mp hx k).1),hn⟩⟩)

end ANNS.ChapterII
