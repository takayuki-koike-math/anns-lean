module

public import Mathlib.Topology.Separation.Regular

/-! # ANNS Mini-Exercise I.3.10: shrinking finite covers

The proof follows the Appendix, pp. 797–799: shrink point neighborhoods, take a
finite subcover of the compact set, and remove the closed bad overlaps. For (iv)
we remove the union of all bad overlaps at once; finiteness makes this union
closed and no point of the compact set is removed. Only regularity is needed
for the shrinking argument, so the stated T3 hypothesis is more than enough.
-/

@[expose] public section

open Set Topology

namespace ANNS.ShrinkingCovers

variable {X ι : Type*} [TopologicalSpace X]

/-- Shrink an open cover of a compact subset of a regular space.
The indexing family itself need not be finite. -/
theorem shrink_compact_cover [RegularSpace X] {Z : Set X} (hZ : IsCompact Z)
    (W : ι → Set X) (hW : ∀ j, IsOpen (W j)) (hcover : Z ⊆ ⋃ j, W j) :
    ∃ V : ι → Set X, (∀ j, IsOpen (V j)) ∧ Z ⊆ ⋃ j, V j ∧
      ∀ j, closure (V j) ⊆ W j := by
  classical
  choose j hj using fun z : Z => mem_iUnion.mp (hcover z.property)
  have hex : ∀ z : Z, ∃ O : Set X, z.val ∈ O ∧ IsOpen O ∧ closure O ⊆ W (j z) := by
    intro z
    simpa only [and_assoc] using
      (hasBasis_opens_closure z.val).mem_iff.mp ((hW (j z)).mem_nhds (hj z))
  choose O hzO hO hclO using hex
  have hOcover : Z ⊆ ⋃ z : Z, O z := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hzO ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hZ.elim_finite_subcover O hO hOcover
  let V : ι → Set X := fun k => ⋃ z ∈ F.filter (fun z => j z = k), O z
  refine ⟨V, ?_, ?_, ?_⟩
  · intro k
    exact isOpen_biUnion fun z _ => hO z
  · intro x hx
    obtain ⟨z, hzF, hxO⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion.mpr ⟨j z, mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hzF, rfl⟩, hxO⟩⟩
  · intro k
    change closure (⋃ z ∈ F.filter (fun z => j z = k), O z) ⊆ W k
    rw [Finset.closure_biUnion]
    apply iUnion₂_subset
    intro z hz
    simpa only [(Finset.mem_filter.mp hz).2] using hclO z

/-- A bad overlap and its closure miss the compact set, provided both closures
already lie in their original cover members. Compactness is not needed here. -/
theorem bad_overlap_misses {Z U V P Q W : Set X} (hW : IsOpen W)
    (hP : closure P ⊆ U) (hQ : closure Q ⊆ V) (htrace : W ∩ Z = (U ∩ V) ∩ Z) :
    closure ((P ∩ Q) \ W) ∩ Z = ∅ := by
  have hbound : closure ((P ∩ Q) \ W) ⊆ (closure P ∩ closure Q) \ W :=
    closure_minimal
      (fun _ hx => ⟨⟨subset_closure hx.1.1, subset_closure hx.1.2⟩, hx.2⟩)
      ((isClosed_closure.inter isClosed_closure).sdiff hW)
  apply Set.subset_empty_iff.mp
  rintro x ⟨hx, hz⟩
  have h := hbound hx
  have hxW : x ∈ W ∩ Z := by
    rw [htrace]
    exact ⟨⟨hP h.1.1, hQ h.1.2⟩, hz⟩
  exact h.2 hxW.1

end ANNS.ShrinkingCovers

namespace ANNS.ChapterI

variable {X ι : Type*} [TopologicalSpace X]

/-- ANNS Mini-Exercise I.3.10(i). Regularity already suffices. -/
theorem mini_exercise_3_10_i [RegularSpace X] {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) : ∃ V, x ∈ V ∧ IsOpen V ∧ closure V ⊆ U := by
  simpa only [and_assoc] using (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hx)

/-- ANNS Mini-Exercise I.3.10(ii), also for an arbitrarily indexed cover. -/
theorem mini_exercise_3_10_ii [RegularSpace X] {Z : Set X} (hZ : IsCompact Z)
    (U W : ι → Set X) (hW : ∀ j, IsOpen (W j)) (hWU : ∀ j, W j ⊆ U j)
    (htrace : ∀ j, W j ∩ Z = U j ∩ Z) (hcover : Z ⊆ ⋃ j, U j) :
    ∃ V : ι → Set X, (∀ j, IsOpen (V j)) ∧ Z ⊆ ⋃ j, V j ∧
      ∀ j, closure (V j) ⊆ W j ∧ W j ⊆ U j := by
  have hWcover : Z ⊆ ⋃ j, W j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨j, (show x ∈ W j ∩ Z by rw [htrace]; exact ⟨hj, hx⟩).1⟩
  obtain ⟨V, hVo, hVc, hV⟩ := ShrinkingCovers.shrink_compact_cover hZ W hW hWcover
  exact ⟨V, hVo, hVc, fun j => ⟨hV j, hWU j⟩⟩

/-- ANNS Mini-Exercise I.3.10(iii): removal preserves the trace on `Z` and
enforces the prescribed overlap. The result also holds for equal indices. -/
theorem mini_exercise_3_10_iii {Z U V P Q W : Set X} (hW : IsOpen W)
    (hP : closure P ⊆ U) (hQ : closure Q ⊆ V) (htrace : W ∩ Z = (U ∩ V) ∩ Z) :
    closure ((P ∩ Q) \ W) ∩ Z = ∅ ∧
    (P \ closure ((P ∩ Q) \ W)) ∩ Z = P ∩ Z ∧
    (P \ closure ((P ∩ Q) \ W)) ∩ Q ⊆ W := by
  have hbad := ShrinkingCovers.bad_overlap_misses hW hP hQ htrace
  refine ⟨hbad, ?_, ?_⟩
  · ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · intro hx
      refine ⟨⟨hx.1, fun hb => ?_⟩, hx.2⟩
      exact Set.notMem_empty x (hbad ▸ (show x ∈ closure ((P ∩ Q) \ W) ∩ Z from ⟨hb, hx.2⟩))
  · rintro x ⟨⟨hxP, hxB⟩, hxQ⟩
    by_contra hxW
    exact hxB (subset_closure ⟨⟨hxP, hxQ⟩, hxW⟩)

/-- ANNS Mini-Exercise I.3.10(iv), with all ordered-pair conditions, including the diagonal. -/
theorem mini_exercise_3_10_iv [RegularSpace X] [Finite ι] {Z : Set X} (hZ : IsCompact Z)
    (U : ι → Set X) (W : ι → ι → Set X) (hW : ∀ j k, IsOpen (W j k))
    (hWU : ∀ j k, W j k ⊆ U j ∩ U k)
    (htrace : ∀ j k, W j k ∩ Z = (U j ∩ U k) ∩ Z) (hcover : Z ⊆ ⋃ j, U j) :
    ∃ V : ι → Set X, (∀ j, IsOpen (V j)) ∧ Z ⊆ ⋃ j, V j ∧
      (∀ j, closure (V j) ⊆ U j) ∧ ∀ j k, V j ∩ V k ⊆ W j k := by
  obtain ⟨P, hPo, hPc, hP⟩ := mini_exercise_3_10_ii hZ U (fun j => W j j)
    (fun j => hW j j) (fun j => (hWU j j).trans inter_subset_left)
    (fun j => by simpa using htrace j j) hcover
  have hPU : ∀ j, closure (P j) ⊆ U j := fun j => (hP j).1.trans (hP j).2
  let B : Set X := ⋃ j, ⋃ k, closure ((P j ∩ P k) \ W j k)
  have hBc : IsClosed B :=
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hBZ : ∀ x ∈ Z, x ∉ B := by
    intro x hx hxb
    obtain ⟨j, k, hjk⟩ := mem_iUnion₂.mp hxb
    have hempty := ShrinkingCovers.bad_overlap_misses (hW j k) (hPU j) (hPU k) (htrace j k)
    exact Set.notMem_empty x (hempty ▸ (show x ∈ closure ((P j ∩ P k) \ W j k) ∩ Z from ⟨hjk, hx⟩))
  refine ⟨fun j => P j \ B, fun j => (hPo j).sdiff hBc, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hPc hx)
    exact mem_iUnion.mpr ⟨j, hj, hBZ x hx⟩
  · exact fun j => (closure_mono sdiff_subset).trans (hPU j)
  · intro j k x hx
    by_contra hxW
    exact hx.1.2 (mem_iUnion₂.mpr ⟨j, k, subset_closure ⟨⟨hx.1.1, hx.2.1⟩, hxW⟩⟩)

end ANNS.ChapterI
