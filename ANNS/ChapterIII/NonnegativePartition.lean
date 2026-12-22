module

public import ANNS.ChapterI.CompactSmoothPartitions

/-! # ANNS III.2.96. Choosing the partition of I.8.19 with nonnegative weights. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped ContDiff Manifold

namespace ANNS.ChapterIII


universe u v w
variable {E : Type v} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {A : Type u}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem partition_nonnegative {U : A → Set M} {K : Set M} (hK : IsCompact K)
    (hU : ∀ i,IsOpen (U i)) (hc : K ⊆ ⋃ i,U i) :
    ∃ Q : CompactSmoothPartition (E := E) U K, ∀ i x, 0 ≤ Q.weight i x := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨P⟩ := FiniteCompactPieces.exists_of_isCompact hK hU hc
  choose L hL hPL hLU using fun i : P.Index ↦
    exists_compact_between (P.compact i) (hU (P.chart i)) (fun x hx ↦ (P.subset i hx).2)
  have hcover : K ⊆ ⋃ i,interior (L i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (P.covers hx)
    exact mem_iUnion.mpr ⟨i,hPL i hi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) hK.isClosed
    (fun i : P.Index ↦ interior (L i)) (fun _ ↦ isOpen_interior) hcover
  refine ⟨{
    Index := P.Index
    finite := inferInstance
    chart := P.chart
    weight := fun i ↦ ρ i
    compact := fun i ↦ (hL i).of_isClosed_subset (isClosed_tsupport _)
      ((hρ i).trans interior_subset)
    subordinate := fun i ↦ (hρ i).trans (interior_subset.trans (hLU i))
    sum_eq_one := fun x hx ↦ ρ.sum_finsupport' x hx (Finset.subset_univ _) },?_⟩
  exact fun i x ↦ ρ.nonneg i x

end ANNS.ChapterIII
